use crate::{HEAD_LEN, LAYER_LEN, RECEIPT_LEN, SIGNATURE_BYTES, SYSTEM, WALLET_CONTEXT};
use basalt_base::{AccountMeta, Error, Instruction, Pubkey};
use sha2::{Digest, Sha256};

fn meta(pubkey: Pubkey, is_signer: bool, is_writable: bool) -> AccountMeta {
    AccountMeta {
        pubkey,
        is_signer,
        is_writable,
    }
}

/// Address derived from a base, a text seed and an owner program.
pub fn create_with_seed(base: &Pubkey, seed: &str, owner: &Pubkey) -> Pubkey {
    let mut hasher = Sha256::new();
    hasher.update(base.0);
    hasher.update(seed.as_bytes());
    hasher.update(owner.0);
    Pubkey(hasher.finalize().into())
}

/// Seed and address of the receipt for one request, from the fee key's 32-byte secret.
pub fn receipt_address(
    secret: &[u8; 32],
    payer: &Pubkey,
    vault: &Pubkey,
    nonce: u64,
    program: &Pubkey,
) -> (String, Pubkey) {
    let mut hasher = Sha256::new();
    hasher.update(secret);
    hasher.update(vault.0);
    hasher.update(nonce.to_le_bytes());
    let digest = hasher.finalize();
    let seed: String = digest[..8].iter().map(|b| format!("{b:02x}")).collect();
    let address = create_with_seed(payer, &seed, program);
    (seed, address)
}

fn seeded(tag: u32, base: &Pubkey, seed: &str) -> Vec<u8> {
    let mut data = tag.to_le_bytes().to_vec();
    data.extend_from_slice(&base.0);
    data.extend_from_slice(&(seed.len() as u64).to_le_bytes());
    data.extend_from_slice(seed.as_bytes());
    data
}

/// System transfer.
pub fn transfer(from: &Pubkey, to: &Pubkey, lamports: u64) -> Instruction {
    let mut data = 2u32.to_le_bytes().to_vec();
    data.extend_from_slice(&lamports.to_le_bytes());
    Instruction {
        program_id: SYSTEM,
        accounts: vec![meta(*from, true, true), meta(*to, false, true)],
        data,
    }
}

/// System account creation at a seeded address.
pub fn create_account_with_seed(
    from: &Pubkey,
    to: &Pubkey,
    base: &Pubkey,
    seed: &str,
    lamports: u64,
    space: u64,
    owner: &Pubkey,
) -> Instruction {
    let mut data = seeded(3, base, seed);
    data.extend_from_slice(&lamports.to_le_bytes());
    data.extend_from_slice(&space.to_le_bytes());
    data.extend_from_slice(&owner.0);
    let mut accounts = vec![meta(*from, true, true), meta(*to, false, true)];
    if base != from {
        accounts.push(meta(*base, true, false));
    }
    Instruction {
        program_id: SYSTEM,
        accounts,
        data,
    }
}

/// System allocation of a seeded address.
pub fn allocate_with_seed(
    address: &Pubkey,
    base: &Pubkey,
    seed: &str,
    space: u64,
    owner: &Pubkey,
) -> Instruction {
    let mut data = seeded(9, base, seed);
    data.extend_from_slice(&space.to_le_bytes());
    data.extend_from_slice(&owner.0);
    Instruction {
        program_id: SYSTEM,
        accounts: vec![meta(*address, false, true), meta(*base, true, false)],
        data,
    }
}

/// System assignment of a seeded address.
pub fn assign_with_seed(
    address: &Pubkey,
    base: &Pubkey,
    seed: &str,
    owner: &Pubkey,
) -> Instruction {
    let mut data = seeded(10, base, seed);
    data.extend_from_slice(&owner.0);
    Instruction {
        program_id: SYSTEM,
        accounts: vec![meta(*address, false, true), meta(*base, true, false)],
        data,
    }
}

/// Instructions that prepare the receipt account before step 1.
pub fn receipt_setup(
    program: &Pubkey,
    payer: &Pubkey,
    address: &Pubkey,
    seed: &str,
    existing: bool,
    top_up: u64,
) -> Vec<Instruction> {
    if !existing {
        return vec![create_account_with_seed(
            payer,
            address,
            payer,
            seed,
            top_up,
            RECEIPT_LEN,
            program,
        )];
    }
    let mut out = Vec::new();
    if top_up > 0 {
        out.push(transfer(payer, address, top_up));
    }
    out.push(allocate_with_seed(
        address,
        payer,
        seed,
        RECEIPT_LEN,
        program,
    ));
    out.push(assign_with_seed(address, payer, seed, program));
    out
}

/// Close an account the sponsor derived with these seed bytes (0 to 32) and return its lamports to the sponsor.
pub fn close(
    program: &Pubkey,
    sponsor: &Pubkey,
    receipt: &Pubkey,
    seed: &[u8],
) -> Result<Instruction, Error> {
    if seed.len() > 32 {
        return Err(Error::Invalid(
            "A close seed holds at most 32 bytes.".into(),
        ));
    }
    Ok(Instruction {
        program_id: *program,
        accounts: vec![meta(*sponsor, true, true), meta(*receipt, false, true)],
        data: [&[7], seed].concat(),
    })
}

/// Create the wallet account.
pub fn initialize(
    program: &Pubkey,
    payer: &Pubkey,
    vault: &Pubkey,
    domain: &[u8; 32],
    key: &[u8; 32],
) -> Instruction {
    let mut data = vec![0];
    data.extend_from_slice(domain);
    data.extend_from_slice(key);
    Instruction {
        program_id: *program,
        accounts: vec![
            meta(*payer, true, true),
            meta(*vault, false, true),
            meta(SYSTEM, false, false),
        ],
        data,
    }
}

/// Withdraw lamports from the wallet to a recipient; a recipient that is the sponsor signs in its place.
#[allow(clippy::too_many_arguments)]
pub fn withdraw(
    program: &Pubkey,
    vault: &Pubkey,
    recipient: &Pubkey,
    receipt: &Pubkey,
    sponsor: &Pubkey,
    amount: u64,
    nonce: u64,
    expiry: u64,
) -> Result<Instruction, Error> {
    if receipt == recipient {
        return Err(Error::Refused(
            "Choose a different recipient address.".to_string(),
        ));
    }
    let mut data = vec![1];
    for value in [amount, nonce, expiry] {
        data.extend_from_slice(&value.to_le_bytes());
    }
    let mut accounts = vec![
        meta(*vault, false, true),
        meta(*recipient, recipient == sponsor, true),
        meta(*receipt, false, false),
    ];
    if recipient != sponsor {
        accounts.push(meta(*sponsor, true, false));
    }
    Ok(Instruction {
        program_id: *program,
        accounts,
        data,
    })
}

/// Install a payment plan with the plan's authorize data.
pub fn authorize(
    program: &Pubkey,
    vault: &Pubkey,
    receipt: &Pubkey,
    sponsor: &Pubkey,
    authorize_data: &[u8],
) -> Instruction {
    Instruction {
        program_id: *program,
        accounts: vec![
            meta(*vault, false, true),
            meta(*receipt, false, false),
            meta(*sponsor, true, false),
        ],
        data: authorize_data.to_vec(),
    }
}

/// Pay the next payment of the installed plan.
pub fn claim(
    program: &Pubkey,
    vault: &Pubkey,
    recipient: &Pubkey,
    amount: u64,
    request: u64,
    next: &[u8; 32],
) -> Instruction {
    let mut data = vec![3];
    data.extend_from_slice(&amount.to_le_bytes());
    data.extend_from_slice(&request.to_le_bytes());
    data.extend_from_slice(next);
    Instruction {
        program_id: *program,
        accounts: vec![meta(*vault, false, true), meta(*recipient, false, true)],
        data,
    }
}

/// Run a call of another program signed by the wallet.
pub fn execute_instruction(
    program: &Pubkey,
    vault: &Pubkey,
    receipt: &Pubkey,
    sponsor: &Pubkey,
    call: &Instruction,
    nonce: u64,
    expiry: u64,
) -> Result<Instruction, Error> {
    let mut accounts = vec![
        meta(*vault, false, true),
        meta(*receipt, false, false),
        meta(call.program_id, false, false),
        meta(*sponsor, true, false),
    ];
    if call.accounts.len() > 61
        || vault == receipt
        || vault == &call.program_id
        || receipt == &call.program_id
        || [vault, receipt, &call.program_id].contains(&sponsor)
        || &call.program_id == program
    {
        return Err(Error::Refused(
            "This asset's transfer request has invalid accounts.".to_string(),
        ));
    }
    let mut flags: Vec<(Pubkey, u8)> = Vec::new();
    let mut metas = Vec::new();
    for item in &call.accounts {
        let address = item.pubkey;
        if item.is_signer && address != *vault && address != *sponsor {
            return Err(Error::Refused(
                "This asset requires an additional signature.".to_string(),
            ));
        }
        let flag = (item.is_writable as u8) << 6 | (item.is_signer as u8) << 7;
        match flags.iter().find(|(key, _)| *key == address) {
            Some((_, seen)) if *seen != flag => {
                return Err(Error::Refused(
                    "The same account appears twice with different signer or writable flags. Give both entries the same flags.".to_string(),
                ))
            }
            Some(_) => {}
            None => flags.push((address, flag)),
        }
        let index = match accounts.iter().position(|m| m.pubkey == address) {
            Some(index) => index,
            None => {
                accounts.push(item.clone());
                accounts.len() - 1
            }
        };
        metas.push(index as u8 | flag);
    }
    accounts[3].is_writable = flags
        .iter()
        .any(|(key, flag)| key == sponsor && flag & 0x40 != 0);
    let mut data = vec![4];
    data.extend_from_slice(&nonce.to_le_bytes());
    data.extend_from_slice(&expiry.to_le_bytes());
    data.push(metas.len() as u8);
    data.extend_from_slice(&metas);
    data.extend_from_slice(&call.data);
    let action = Instruction {
        program_id: *program,
        accounts,
        data,
    };
    last_fits(program, sponsor, std::slice::from_ref(&action))?;
    Ok(action)
}

/// Refuses when the last transaction, with these instructions between its proof step and its receipt close, carries more than 64 keys.
pub fn last_fits(program: &Pubkey, payer: &Pubkey, last: &[Instruction]) -> Result<(), Error> {
    let mut keys = vec![*payer, *program];
    for ix in last {
        keys.push(ix.program_id);
        keys.extend(ix.accounts.iter().map(|m| m.pubkey));
    }
    keys.sort_by_key(|key| key.0);
    keys.dedup();
    if keys.len() > 64 {
        return Err(Error::Refused(format!(
            "This call needs {} accounts in one transaction; the limit is 64. Use fewer distinct accounts.",
            keys.len()
        )));
    }
    Ok(())
}

/// Bytes the program writes in the receipt once step 1 has checked the request.
pub fn expected_receipt(key: &[u8; 32], digest: &[u8; 32]) -> Vec<u8> {
    let context = WALLET_CONTEXT.as_bytes();
    let mut hasher = Sha256::new();
    hasher.update([0, context.len() as u8]);
    hasher.update(context);
    hasher.update(digest);
    let mut out = vec![6];
    out.extend_from_slice(key);
    out.extend_from_slice(&hasher.finalize());
    out
}

/// Instructions of the three steps: setup and begin, the middle layers, the last layers with the action and close.
#[allow(clippy::too_many_arguments)]
pub fn packets(
    program: &Pubkey,
    payer: &Pubkey,
    receipt: &Pubkey,
    seed: &str,
    key: &[u8; 32],
    first: &[Instruction],
    proof: &[u8],
    digest: &[u8; 32],
    last: &[Instruction],
) -> Result<[Vec<Instruction>; 3], Error> {
    if proof.len() != SIGNATURE_BYTES {
        return Err(Error::Invalid(format!(
            "the proof has {} bytes; {SIGNATURE_BYTES} expected",
            proof.len()
        )));
    }
    let context = WALLET_CONTEXT.as_bytes();
    let split = HEAD_LEN + 5 * LAYER_LEN;
    let accounts = vec![meta(*payer, true, true), meta(*receipt, false, true)];
    let step = |tag: u8, parts: &[&[u8]]| {
        let mut data = vec![tag];
        data.extend_from_slice(seed.as_bytes());
        for part in parts {
            data.extend_from_slice(part);
        }
        Instruction {
            program_id: *program,
            accounts: accounts.clone(),
            data,
        }
    };
    let begin = step(
        5,
        &[
            key,
            &proof[..HEAD_LEN],
            &[context.len() as u8],
            context,
            digest,
        ],
    );
    let mut one = first.to_vec();
    one.push(begin);
    let mut three = vec![step(6, &[&proof[split..]])];
    three.extend_from_slice(last);
    three.push(close(program, payer, receipt, seed.as_bytes())?);
    Ok([one, vec![step(6, &[&proof[HEAD_LEN..split]])], three])
}
