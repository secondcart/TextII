import Game.Topics.BasicExercises

open Set

World "BasicExercises"
Level 36
Title "符号反転は全単射"

Introduction "
第35問で確かめた逆写像を備えた `TextII.negEquiv : ℤ ≃ ℤ` から、単射性と全射性をどう取り出せますか。
"

/-- 符号反転は全単射。 -/
Statement : Function.Bijective TextII.negEquiv := by
  Hint "全単射性を単射性と全射性の二つに分けます。"
  Hint (hidden := true) "入力例　`constructor`"
  constructor
  Hint "逆写像を備えた `Equiv` の `.injective` を使います。"
  Hint (hidden := true) "入力例　`exact TextII.negEquiv.injective`"
  exact TextII.negEquiv.injective
  Hint "同じ `Equiv` から `.surjective` を取り出します。"
  Hint (hidden := true) "入力例　`exact TextII.negEquiv.surjective`"
  exact TextII.negEquiv.surjective

NewDefinition TextII.negEquiv
NewTheorem TextII.negInv

Conclusion "
### 紙の証明
`−m = −n` なら両辺の符号を反転して `m = n` を得るので単射です。また、どんな整数 `y` に対しても `−y` がその原像になるので全射です。よって符号反転は全単射です。
"
