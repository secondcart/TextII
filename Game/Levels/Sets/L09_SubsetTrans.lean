import Game.Topics.Sets

World "Sets"
Level 9
Title "部分集合の推移性"

Introduction "
A の任意の元は B に属し、B の任意の元は C に属します。前ワールドの前件肯定を二回使います。
"

/-- 部分集合の推移性。表示された命題を証明してください。 -/
Statement {α : Type*} (A B C : Set α) (hAB : A ⊆ B) (hBC : B ⊆ C) : A ⊆ C := by
  Hint "`intro x hx` で A の任意の元を取ります。"
  intro x hx
  Hint "`have hxB : {x} ∈ B := {hAB} {hx}` で B への所属を追加します。"
  have hxB : x ∈ B := hAB hx
  Hint "`apply {hBC}` で C への所属を B への所属に帰着します。"
  apply hBC
  Hint "`exact {hxB}` で B への所属を使います。"
  exact hxB

Conclusion "
包含の推移性は含意の連鎖です。`have` で中間の事実を明示しました。
"
