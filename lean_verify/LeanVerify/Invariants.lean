import LeanVerify.Transitions
namespace LeanVerify
def microtipSupplySafe (st : ContractState) : Prop :=
  st.totalSupply <= microtipMaxCap ∧ st.senderBalance <= st.totalSupply
end LeanVerify
