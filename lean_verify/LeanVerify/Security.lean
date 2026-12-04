import LeanVerify.Invariants
namespace LeanVerify
theorem microtip_reentrancy_blocked (st : ContractState) (amt val : Nat)
    (hLock : st.locked != 1) : microtipMint st amt val = none := by
  simp [microtipMint, hLock]

theorem microtip_underpaid_rejected (st : ContractState) (amt val : Nat)
    (hUnder : val < amt * microtipUnitCostWei) : microtipMint st amt val = none := by
  unfold microtipMint
  simp [Nat.not_le_of_lt hUnder]

theorem microtip_zero_owner_rejected (st : ContractState) :
    microtipAcceptOwner st 0 = none := by
  simp [microtipAcceptOwner]
end LeanVerify
