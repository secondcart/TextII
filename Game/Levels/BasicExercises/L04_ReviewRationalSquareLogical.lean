import Game.Topics.BasicExercises

open Set

World "BasicExercises"
Level 4
Title "演習28.2(3)：有理数解の不存在の二つの表現"

Introduction "ここで証明するのは二つの翻訳の論理的同値性であり、平方根2の無理性そのものではありません。"

/-- 演習28.2(3)：有理数解の不存在の二つの表現。 -/
Statement : (¬ ∃ x : ℚ, x ^ 2 = 2) ↔ (∀ x : ℚ, x ^ 2 ≠ 2) := by
  Hint "同値の二方向を示します。"
  constructor
  Hint "解が存在しないと仮定して、任意の解候補を取ります。"
  intro h x hx
  Hint "存在命題の証人を組み立てると矛盾します。"
  exact h ⟨x, hx⟩
  Hint "どの有理数も解でないと仮定します。"
  intro h he
  Hint "存在命題から証人を取り出します。"
  rcases he with ⟨x, hx⟩
  Hint "その証人について全称命題を適用します。"
  exact h x hx

NewTheorem TextII.reviewSmallerPositive

Conclusion "この問題をクリアしました。どの仮定をどこで使ったか振り返りましょう。"
