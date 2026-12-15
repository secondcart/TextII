import Game.Topics.NaturalConstruction

/-! 講座の補足：Lean の帰納型と再帰的関数。ZFC 内での構成ではない。 -/
namespace TextII.World25Supplement
set_option autoImplicit false

inductive MyNat where
  | zero : MyNat
  | succ : MyNat → MyNat

example (n : ℕ) : Nat.succ n ≠ 0 := by
  exact Nat.succ_ne_zero n

example (m n : ℕ) (h : Nat.succ m = Nat.succ n) : m = n := by
  exact Nat.succ.inj h

example (n k : ℕ) : TextII.addRec n k = n + k := by
  induction k with
  | zero => exact TextII.addRecEqZero n
  | succ k ih => exact TextII.addRecEqStep n k ih

#check Nat.rec
#check MyNat.rec
#eval TextII.addRec 3 2
#eval TextII.addRec 4 0
#eval TextII.addRec 2 5
#print axioms TextII.omegaInduction
#print axioms TextII.omegaMembers
#print axioms TextII.positiveInductionSet
#print axioms TextII.setSuccInjective
#print axioms TextII.addRecEq

end TextII.World25Supplement
