import Game.Topics.Bijections

World "Bijections"
Level 9
Title "一次写像は全単射"

Introduction "
第2問と第4問の結果を合わせると、`2 * x + 1 = y` の解の個数はいくつでしょうか。単射と全射の両方を満たす写像を**全単射**と呼び、Lean では `Function.Bijective` と書きます。
"

/-- 一次写像は全単射。 -/
Statement : Function.Bijective TextII.affine := by
  Hint "全単射は単射性と全射性の連言です。"
  Hint (hidden := true) "入力例　`constructor`"
  constructor
  Hint "第2問で証明した単射性を使います。"
  Hint (hidden := true) "入力例　`exact TextII.affineInjective`"
  exact TextII.affineInjective
  Hint "第4問で証明した全射性を使います。"
  Hint (hidden := true) "入力例　`exact TextII.affineSurjective`"
  exact TextII.affineSurjective

NewDefinition Function.Bijective
NewTheorem TextII.affineInjective TextII.affineSurjective TextII.surjIffRangeUniv TextII.squareNotInjective TextII.squareNotSurjective

Conclusion "
### 証明を振り返る
各 y の原像は、全射性から少なくとも一つ、単射性から高々一つです。したがって一次写像は全単射です。
"
