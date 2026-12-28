import Game.Topics.CompositionQuotients

World "CompositionQuotients"
Level 34
Title "総仕上げ：商集合と像の間の全単射"

Introduction "
元の f に単射性も全射性も仮定していません。入力を同じ出力ごとにまとめ、終域を像に絞ると、なぜ両方の性質がそろうのでしょうか。
"

/-- 総仕上げ：商集合と像の間の全単射。 -/
Statement {α β : Type*} (f : α → β) : Function.Bijective (TextII.quotientToRange f) := by
  Hint "単射性と全射性を分けます。"
  Hint (hidden := true) "入力例　`constructor`"
  constructor
  Hint "単射性は第32問の `TextII.quotientToRangeInjective` で示しました。"
  Hint (hidden := true) "入力例　`exact TextII.quotientToRangeInjective {f}`"
  exact TextII.quotientToRangeInjective f
  Hint "全射性を示すには、第33問の `TextII.quotientToRangeSurjective` を {f} に使いましょう。"
  Hint (hidden := true) "入力例　`exact TextII.quotientToRangeSurjective {f}`"
  exact TextII.quotientToRangeSurjective f

NewTheorem TextII.quotientToRangeSurjective TextII.quotientToRangeBijective

Conclusion "
### 証明を振り返る
同じ出力を取る入力を一つの類にまとめると、一つの出力にちょうど一つの類が対応します。これで商集合と像の全単射が得られました。

### 紙で考える課題

整数の平方写像 `f : ℤ → ℤ`、`f n = n ^ 2` を考えます。`TextII.fiberSetoid f` による 0, 1, 2, 3 の同値類と、その行き先を表にしましょう。一般の類の形と、像の各元にちょうど一つの類が対応する理由も説明してください。
"
