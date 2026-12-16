import Game.Topics.CompositionQuotients

World "CompositionQuotients"
Level 34
Title "総仕上げ：商集合と像の間の全単射"

Introduction "
同じ値をとる入力を一つにまとめ、出力を実際の像に制限します。この二つの操作がそれぞれ単射性と全射性にどう働くかを考えます。

同値関係・商型・写像・像・単射と全射を組み合わせる補充演習です。
"

/-- 総仕上げ：商集合と像の間の全単射。 -/
Statement {α β : Type*} (f : α → β) : Function.Bijective (TextII.quotientToRange f) := by
  Hint (strict := true) "単射性と全射性を分けます。"
  Hint (hidden := true) (strict := true) "入力例　`constructor`"
  constructor
  Hint (strict := true) "前問までに証明した単射性を利用します。"
  Hint (hidden := true) (strict := true) "入力例　`exact TextII.quotientToRangeInjective {f}`"
  exact TextII.quotientToRangeInjective f
  Hint (strict := true) "目標は `Function.Surjective (TextII.quotientToRange {f})` です。前問の全射性を利用します。"
  Hint (hidden := true) (strict := true) "入力例　`exact TextII.quotientToRangeSurjective {f}`"
  exact TextII.quotientToRangeSurjective f

NewTheorem TextII.quotientToRangeSurjective TextII.quotientToRangeBijective

Conclusion "
### 証明を振り返る
同じ出力を取る入力を一つの類にまとめると、一つの出力にちょうど一つの類が対応します。これで商集合と像の全単射が得られました。
"
