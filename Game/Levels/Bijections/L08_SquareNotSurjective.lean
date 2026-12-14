import Game.Topics.Bijections

World "Bijections"
Level 8
Title "平方写像は全射でない"

Introduction "終域は実数全体ですが、平方写像の像は非負の実数です。"

/-- 平方写像は全射でない。 -/
Statement : ¬ Function.Surjective TextII.squareMap := by
  Hint "平方写像が全射だと仮定します。"
  intro hf
  Hint "出力 -1 を選び、それに対応する入力 x と等号 hx を取り出します。"
  rcases hf (-1) with ⟨x, hx⟩
  Hint "平方写像の定義を展開します。"
  change x ^ 2 = -1 at hx
  Hint "平方は非負であることを追加します。"
  have hn : 0 ≤ x ^ 2 := sq_nonneg x
  Hint "x の平方が -1 であることと非負性は矛盾します。"
  linarith


Conclusion "非全射性の証明には、到達できない終域の元を一つ選びます。"
