use basalt_base::{Error, Pubkey};
use sha2::{Digest, Sha256};

/// Request to withdraw lamports to one recipient, presented by the sponsor.
pub fn withdraw_message(
    scope: &[u8],
    sponsor: &[u8; 32],
    recipient: &[u8; 32],
    amount: u64,
    nonce: u64,
    expiry: u64,
) -> Vec<u8> {
    let mut out = b"Basalt/withdraw/3".to_vec();
    out.extend_from_slice(scope);
    out.extend_from_slice(sponsor);
    out.extend_from_slice(recipient);
    for value in [amount, nonce, expiry] {
        out.extend_from_slice(&value.to_le_bytes());
    }
    out
}

/// Request to install a payment plan whose first link is `head`.
pub fn plan_message(
    scope: &[u8],
    sponsor: &[u8; 32],
    nonce: u64,
    expiry: u64,
    head: &[u8; 32],
) -> Vec<u8> {
    let mut out = b"Basalt/plan/3".to_vec();
    out.extend_from_slice(scope);
    out.extend_from_slice(sponsor);
    out.extend_from_slice(&nonce.to_le_bytes());
    out.extend_from_slice(&expiry.to_le_bytes());
    out.extend_from_slice(head);
    out
}

/// One link of a payment plan.
pub fn pay_message(
    scope: &[u8],
    recipient: &[u8; 32],
    amount: u64,
    nonce: u64,
    expiry: u64,
    next_link: &[u8; 32],
) -> Vec<u8> {
    let mut out = b"Basalt/pay/2".to_vec();
    out.extend_from_slice(scope);
    out.extend_from_slice(recipient);
    for value in [amount, nonce, expiry] {
        out.extend_from_slice(&value.to_le_bytes());
    }
    out.extend_from_slice(next_link);
    out
}

/// Request to run one call; each account is (address, writable, signer). At most 255 accounts; signing refuses more than 61.
pub fn execute_message(
    scope: &[u8],
    sponsor: &[u8; 32],
    nonce: u64,
    expiry: u64,
    target: &[u8; 32],
    accounts: &[([u8; 32], bool, bool)],
    data: &[u8],
) -> Vec<u8> {
    let mut out = b"Basalt/execute/3".to_vec();
    out.extend_from_slice(scope);
    out.extend_from_slice(sponsor);
    out.extend_from_slice(&nonce.to_le_bytes());
    out.extend_from_slice(&expiry.to_le_bytes());
    out.extend_from_slice(target);
    out.push(u8::try_from(accounts.len()).expect("at most 255 accounts"));
    for (address, writable, signer) in accounts {
        out.extend_from_slice(address);
        out.push(*writable as u8 | (*signer as u8) << 1);
    }
    out.extend_from_slice(data);
    out
}

/// One payment of an installed plan, as printed for `claim`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct PlanPayment {
    pub recipient: String,
    pub amount: u64,
    pub nonce: u64,
    pub next: [u8; 32],
    pub claim_data: Vec<u8>,
}

/// A payment plan: its first link, the authorize data and its payments in order.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Plan {
    pub head: [u8; 32],
    pub authorize_data: Vec<u8>,
    pub payments: Vec<PlanPayment>,
}

/// The signed plan request and the chain of its payments.
pub fn payment_plan(
    scope: &[u8; 128],
    sponsor: &[u8; 32],
    nonce: u64,
    expiry: u64,
    payments: &[([u8; 32], u64)],
) -> Result<(Vec<u8>, Plan), Error> {
    if nonce as u128 + 1 + payments.len() as u128 >= 1 << 64 {
        return Err(Error::Refused(
            "The wallet cannot make enough requests to finish this plan.".to_string(),
        ));
    }
    let mut head = [0u8; 32];
    let mut claims = Vec::new();
    for (index, (recipient, amount)) in payments.iter().enumerate().rev() {
        if *amount == 0 {
            return Err(Error::Refused(
                "Each payment must be at least 1 lamport.".to_string(),
            ));
        }
        if recipient[..] == scope[32..64] || recipient[..] == scope[64..96] || *recipient == [0; 32]
        {
            return Err(Error::Refused(
                "That address cannot receive payments from this wallet.".to_string(),
            ));
        }
        let number = nonce + 1 + index as u64;
        let mut claim_data = vec![3];
        claim_data.extend_from_slice(&amount.to_le_bytes());
        claim_data.extend_from_slice(&number.to_le_bytes());
        claim_data.extend_from_slice(&head);
        claims.push(PlanPayment {
            recipient: Pubkey(*recipient).to_string(),
            amount: *amount,
            nonce: number,
            next: head,
            claim_data,
        });
        head = Sha256::digest(pay_message(
            scope, recipient, *amount, number, expiry, &head,
        ))
        .into();
    }
    let mut authorize_data = vec![2];
    authorize_data.extend_from_slice(&nonce.to_le_bytes());
    authorize_data.extend_from_slice(&expiry.to_le_bytes());
    authorize_data.extend_from_slice(&head);
    claims.reverse();
    Ok((
        plan_message(scope, sponsor, nonce, expiry, &head),
        Plan {
            head,
            authorize_data,
            payments: claims,
        },
    ))
}
