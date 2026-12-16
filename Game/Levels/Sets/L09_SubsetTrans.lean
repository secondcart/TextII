import Game.Topics.Sets

World "Sets"
Level 9
Title "部分集合の推移性"

Introduction "
A の任意の元は B に属し、B の任意の元は C に属します。前ワールドの前件肯定を二回使います。
"

/-- 部分集合の推移性。表示された命題を証明してください。 -/
Statement {α : Type*} (A B C : Set α) (hAB : A ⊆ B) (hBC : B ⊆ C) : A ⊆ C := by
  Hint "仮定を置くか、任意の対象を固定する。"
  Hint (hidden := true) "`intro x hx` で A の任意の元を取ります。"
  intro x hx
  Hint (strict := true) "後で利用する中間結果を証明する。"
  Hint (hidden := true) "`have hxB : {x} ∈ B := {hAB} {hx}` で B への所属を追加します。"
  have hxB : x ∈ B := hAB hx
  Hint "結論を導く定理の前提を新たな目標とする。"
  Hint (hidden := true) "`apply {hBC}` で C への所属を B への所属に帰着します。"
  apply hBC
  Hint "得られた証明を現在の結論に適用する。"
  Hint (hidden := true) "`exact {hxB}` で B への所属を使います。"
  exact hxB

Conclusion "
包含の推移性は含意の連鎖です。`have` で中間の事実を明示しました。
"
