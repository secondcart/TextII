import Game.Topics.Maps

World "Maps"
Level 34
Title "演習13.6-C：二つの合成写像は異なる"

Introduction "全ての入力で一致することと、一つの反例があることを使い分けます。"

/-- 演習13.6-C：二つの合成写像は異なる。表示された命題を証明してください。 -/
Statement : TextII.addOne ∘ TextII.doubleMap ≠ TextII.doubleMap ∘ TextII.addOne := by
  Hint "二つの写像が等しいと仮定します。"
  intro h
  Hint "入力0に対する出力の等号を取り出します。"
  have hv := congrArg (fun k : ℝ → ℝ => k 0) h
  Hint "定義を展開して具体的な等号にします。"
  change 2 * (0 : ℝ) + 1 = 2 * (0 + 1) at hv
  Hint "1と2の等号は成立しないので矛盾です。"
  norm_num at hv

NewTheorem TextII.doubleAfterAdd TextII.differentCompositions

Conclusion "写像の章の総仕上げです。次は単射・全射・全単射を学びます。"
