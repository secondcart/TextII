import Game.Topics.CompositionQuotients

World "CompositionQuotients"
Level 34
Title "総仕上げ：商集合と像の間の全単射"

Introduction "同値関係・商型・写像・像・単射と全射を組み合わせる補充演習です。"

/-- 総仕上げ：商集合と像の間の全単射。 -/
Statement {α β : Type*} (f : α → β) : Function.Bijective (TextII.quotientToRange f) := by
  Hint "単射性と全射性を分けます。"
  Hint (hidden := true) "入力例：`constructor`。変数名は画面に合わせてください。"
  constructor
  Hint "前問までに証明した単射性を利用します。"
  Hint (hidden := true) "入力例：`exact TextII.quotientToRangeInjective f`。変数名は画面に合わせてください。"
  exact TextII.quotientToRangeInjective f
  Hint "前問の全射性を利用します。"
  Hint (hidden := true) "入力例：`exact TextII.quotientToRangeSurjective f`。変数名は画面に合わせてください。"
  exact TextII.quotientToRangeSurjective f

NewTheorem TextII.quotientToRangeSurjective

NewTheorem TextII.quotientToRangeBijective

Conclusion "商集合と像の自然な全単射を得ました。今後の同型定理につながります。\n\n### 証明の流れとLeanの対応\n1. 結論を構成する条件を個別に示す。 単射性と全射性を分けます。 Lean：`constructor`\n2. 得られた証明を現在の結論に適用する。 前問までに証明した単射性を利用します。 Lean：`exact TextII.quotientToRangeInjective f`\n3. 得られた証明を現在の結論に適用する。 前問の全射性を利用します。 Lean：`exact TextII.quotientToRangeSurjective f`"
