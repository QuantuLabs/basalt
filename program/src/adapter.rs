use super::entry::{self, Done, ResultOf, Runtime, MAX_ACCOUNTS};
use basalt_core::{self as logic, MAX_CPI_ACCOUNTS};
use basalt_slh::receipt;
use core::mem::MaybeUninit;
use pinocchio::{
    cpi::{invoke_signed_with_bounds, Seed, Signer},
    entrypoint::{InstructionContext, MaybeAccount},
    error::ProgramError,
    instruction::{InstructionAccount, InstructionView},
    sysvars::{clock::CLOCK_ID, get_sysvar, rent::Rent, Sysvar},
    AccountView, Address, ProgramResult,
};
use pinocchio_system::instructions::{Allocate, Assign, Transfer};
use solana_sha256_hasher::hashv;

pinocchio::lazy_program_entrypoint!(process_instruction);
pinocchio::no_allocator!();
pinocchio::nostd_panic_handler!();

fn process_instruction(mut context: InstructionContext) -> ProgramResult {
    let count = context.remaining() as usize;
    entry::account_count(count)?;
    let mut slots = [const { MaybeUninit::<AccountView>::uninit() }; MAX_ACCOUNTS];
    entry::read_accounts(count, &mut |i| {
        if let MaybeAccount::Account(account) = context.next_account()? {
            slots[i].write(account);
            Ok(true)
        } else {
            Ok(false)
        }
    })?;
    // SAFETY: the loop above initialized the first `count` slots.
    let accounts =
        unsafe { core::slice::from_raw_parts(slots.as_ptr().cast::<AccountView>(), count) };
    let program_id = context.program_id()?;
    entry::dispatch(
        &mut Solana(program_id),
        accounts,
        context.instruction_data()?,
    )
}

struct Solana<'p>(&'p Address);

impl<'a> Runtime<'a> for Solana<'_> {
    type Account = AccountView;
    type Call = (
        [&'a AccountView; MAX_CPI_ACCOUNTS],
        [InstructionAccount<'a>; MAX_CPI_ACCOUNTS],
    );
    type Rent = Rent;

    fn program_id(&self) -> &[u8; 32] {
        self.0.as_array()
    }
    fn address<'v>(&self, a: &'v AccountView) -> &'v [u8; 32] {
        a.address().as_array()
    }
    fn writable(&self, a: &AccountView) -> bool {
        a.is_writable()
    }
    fn executable(&self, a: &AccountView) -> bool {
        a.executable()
    }
    fn owned(&self, a: &AccountView) -> bool {
        a.owned_by(self.0)
    }
    fn data_len(&self, a: &AccountView) -> usize {
        a.data_len()
    }
    fn lamports(&self, a: &AccountView) -> u64 {
        a.lamports()
    }
    fn set_lamports(&mut self, a: &AccountView, value: u64) {
        a.set_lamports(value)
    }
    type ReadGuard = pinocchio::account::Ref<'a, [u8]>;
    type WriteGuard = pinocchio::account::RefMut<'a, [u8]>;
    fn borrow(&mut self, a: &'a AccountView) -> ResultOf<Self::ReadGuard> {
        a.try_borrow()
    }
    fn bytes(guard: &Self::ReadGuard) -> &[u8] {
        guard
    }
    fn release(&mut self, guard: Self::ReadGuard) {
        drop(guard)
    }
    fn borrow_mut(&mut self, a: &'a AccountView) -> ResultOf<Self::WriteGuard> {
        a.try_borrow_mut()
    }
    fn bytes_mut(guard: &mut Self::WriteGuard) -> &mut [u8] {
        guard
    }
    fn release_mut(&mut self, guard: Self::WriteGuard) {
        drop(guard)
    }
    fn clock(&self) -> ResultOf<u64> {
        let mut slot = [0; 8];
        get_sysvar(&mut slot, &CLOCK_ID, 0)?;
        Ok(u64::from_le_bytes(slot))
    }
    fn rent(&self) -> ResultOf<Rent> {
        Rent::get()
    }
    fn per_byte(&self, rent: &Rent) -> u64 {
        unsafe { *(rent as *const Rent as *const u64) }
    }
    fn minimum(&self, rent: &Rent, length: usize) -> ResultOf<u64> {
        rent.try_minimum_balance(length)
    }
    fn derive(&self, seeds: &[&[u8]]) -> Option<[u8; 32]> {
        Address::create_program_address(seeds, self.0)
            .ok()
            .map(|a| a.to_bytes())
    }
    fn hash(&self, parts: &[&[u8]]) -> [u8; 32] {
        hashv(parts).to_bytes()
    }
    fn binding(&self, context: &[u8], message: &[u8]) -> Option<[u8; 32]> {
        receipt::binding(context, message)
    }
    fn proves(data: &[u8], key: &[u8; 32], binding: &[u8; 32]) -> bool {
        receipt::proves(data, key, binding)
    }
    fn call_accounts(target: &'a AccountView) -> Self::Call {
        (
            [target; MAX_CPI_ACCOUNTS],
            core::array::from_fn(|_| InstructionAccount::readonly(target.address())),
        )
    }
    fn put_meta(
        call: &mut Self::Call,
        i: usize,
        account: &'a AccountView,
        writable: bool,
        signer: bool,
    ) {
        call.0[i] = account;
        call.1[i] = InstructionAccount::new(account.address(), writable, signer);
    }
    #[inline(never)]
    fn invoke(
        &mut self,
        target: &AccountView,
        call: &Self::Call,
        count: usize,
        data: &[u8],
        bytes: &[&[u8]; 4],
    ) -> Done {
        let seeds = bytes.map(Seed::from);
        invoke_signed_with_bounds::<{ logic::MAX_CPI_ACCOUNTS }>(
            &InstructionView {
                program_id: target.address(),
                accounts: call.1.get(..count).ok_or(ProgramError::InvalidArgument)?,
                data,
            },
            call.0.get(..count).ok_or(ProgramError::InvalidArgument)?,
            &[Signer::from(&seeds)],
        )
    }
    fn signer(&self, a: &AccountView) -> bool {
        a.is_signer()
    }
    fn system_id(&self) -> &[u8; 32] {
        pinocchio_system::ID.as_array()
    }
    fn system_owned(&self, a: &AccountView) -> bool {
        a.owned_by(&pinocchio_system::ID)
    }
    fn find(&self, seeds: &[&[u8]]) -> Option<([u8; 32], u8)> {
        Address::try_find_program_address(seeds, self.0).map(|(a, bump)| (a.to_bytes(), bump))
    }
    fn resize(&mut self, a: &AccountView, length: usize) -> Done {
        a.resize(length)
    }
    fn transfer(&mut self, payer: &AccountView, vault: &AccountView, lamports: u64) -> Done {
        Transfer {
            from: payer,
            to: vault,
            lamports,
        }
        .invoke()
    }
    fn allocate(&mut self, vault: &AccountView, space: u64, bytes: &[&[u8]; 4]) -> Done {
        let seeds = bytes.map(Seed::from);
        Allocate {
            account: vault,
            space,
        }
        .invoke_signed(&[Signer::from(&seeds)])
    }
    fn assign(&mut self, vault: &AccountView, bytes: &[&[u8]; 4]) -> Done {
        let seeds = bytes.map(Seed::from);
        Assign {
            account: vault,
            owner: self.0,
        }
        .invoke_signed(&[Signer::from(&seeds)])
    }
    fn close_account(&mut self, a: &AccountView) -> Done {
        a.close()
    }
    fn receipt_start(
        data: &mut [u8],
        key: &[u8; 32],
        context: &[u8],
        message: &[u8],
        head: &[u8],
    ) -> Done {
        receipt::start(data, key, context, message, head).map_err(entry::fault)
    }
    fn receipt_step(data: &mut [u8], layers: &[u8]) -> Done {
        receipt::step(data, layers).map_err(entry::fault)
    }
}
