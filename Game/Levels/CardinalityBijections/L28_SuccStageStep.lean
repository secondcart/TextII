import Game.Topics.CardinalityBijections

open Set

World "CardinalityBijections"
Level 28
Title "自然数の例：Aₙ₊₁ の形"

Introduction "Aₙ が2nだけからなると仮定し、二回後続写像を適用した集合を求めます。"

/-- 自然数の例：Aₙ₊₁ の形。 -/
Statement (n : ℕ) (ih : TextII.sbStage Nat.succ Nat.succ n = ({2 * n} : Set ℕ)) : TextII.sbStage Nat.succ Nat.succ (n + 1) = ({2 * (n + 1)} : Set ℕ) := by
  Hint "集合の外延性を使います。"
  apply Set.ext
  Hint "任意の a について所属を比較します。"
  intro a
  Hint "像の所属条件と一点集合の所属条件を展開します。"
  change (∃ x ∈ TextII.sbStage Nat.succ Nat.succ n, Nat.succ (Nat.succ x) = a) ↔ a = 2 * (n + 1)
  Hint "帰納法の仮定を使います。"
  rw [ih]
  Hint "同値を二方向に分けます。"
  constructor
  Hint "左辺の存在命題を仮定します。"
  intro h
  Hint "証人と所属、等号を取り出します。"
  rcases h with ⟨x, hx, heq⟩
  Hint "一点集合への所属を等号に変換します。"
  have hx' : x = 2 * n := Set.mem_singleton_iff.mp hx
  Hint "二回後続を取った値を計算します。"
  omega
  Hint "逆方向では a の値の等号を仮定します。"
  intro ha
  Hint "2n を証人に選びます。"
  refine ⟨2 * n, ?_, ?_⟩
  Hint "証人が一点集合に属することを示します。"
  exact Set.mem_singleton_iff.mpr rfl
  Hint "合成後の値の等号を示します。"
  omega

NewTheorem TextII.succStageZero

Conclusion "ここで証明した内容を次の問題でも利用します。"
