import LeanVerify.Correctness
namespace LeanVerify
def microtipInit : ContractState :=
  { owner := 1, pendingOwner := 2, locked := 1, totalSupply := 0, senderBalance := 0 }
example : (microtipMint microtipInit 2 (2 * microtipUnitCostWei)).isSome = true := by decide
example : microtipMint { microtipInit with locked := 2 } 1 microtipUnitCostWei = none := by decide
example : microtipAcceptOwner microtipInit 0 = none := by decide
end LeanVerify
