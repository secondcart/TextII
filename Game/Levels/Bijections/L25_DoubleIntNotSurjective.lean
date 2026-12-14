import Game.Topics.Bijections

World "Bijections"
Level 25
Title "演習14.4(1)-B：整数の二倍は全射でない"

Introduction "同じ二倍の式でも、実数上と整数上では全射性が異なります。"

/-- 演習14.4(1)-B：整数の二倍は全射でない。 -/
Statement : ¬ Function.Surjective TextII.doubleInt := by
  Hint "全射だと仮定します。"
  intro hf
  Hint "出力 1 を選び、その入力 n が存在すると仮定します。"
  rcases hf 1 with ⟨n, hn⟩
  Hint "二倍写像の定義を展開します。"
  change 2 * n = 1 at hn
  Hint "整数の二倍は 1 にはなれません。"
  omega


Conclusion "整数の二倍写像は単射ですが全射ではありません。"
