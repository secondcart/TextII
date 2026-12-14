import Game.Topics.Maps

World "Maps"
Level 24
Title "合成は一般に可換でない"

Introduction "写像が異なることを示すには、値が異なる入力を一つ選べば十分です。"

/-- 合成は一般に可換でない。表示された命題を証明してください。 -/
Statement : TextII.squareMap ∘ TextII.addOne ≠ TextII.addOne ∘ TextII.squareMap := by
  Hint "二つの写像が等しいと仮定します。"
  intro h
  Hint "入力1における値の等号を取り出します。"
  have hval := congrArg (fun k : ℝ → ℝ => k 1) h
  Hint "合成の定義を展開して具体的な数値の等号にします。"
  change ((1 : ℝ) + 1) ^ 2 = 1 ^ 2 + 1 at hval
  Hint "4と2の等号は矛盾です。"
  norm_num at hval

Conclusion "合成は一般に可換ではありません。"
