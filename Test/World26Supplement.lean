import Game.Topics.NumberConstruction

open Set

namespace TextII

-- 通常の Lean ファイルでは calc も使える。数学的な消去則との対応。
theorem intRelTransCalc (p q r : IntPair) (hpq : intRel p q) (hqr : intRel q r) : intRel p r := by
  change p.1 + q.2 = p.2 + q.1 at hpq
  change q.1 + r.2 = q.2 + r.1 at hqr
  change p.1 + r.2 = p.2 + r.1
  have h : (p.1 + r.2) + q.2 = (p.2 + r.1) + q.2 := by
    calc
      (p.1 + r.2) + q.2 = (p.1 + q.2) + r.2 := by ring
      _ = (p.2 + q.1) + r.2 := by rw [hpq]
      _ = p.2 + (q.1 + r.2) := by ring
      _ = p.2 + (q.2 + r.1) := by rw [hqr]
      _ = (p.2 + r.1) + q.2 := by ring
  exact Nat.add_right_cancel h

-- 上限の不存在は、有理数に平方が2の元がないという条件を仮定する。
example (h : ∀ s : ℚ, s ^ 2 ≠ 2) : ¬ ∃ s : ℚ, IsLUB sqrtCut s :=
  sqrtCutNoSup h

#print axioms intMulRespect
#print axioms ratRelTrans
#print axioms seqRelTrans
#print axioms sqrtCutIsCut
#print axioms sqrtCutNoSup

end TextII
