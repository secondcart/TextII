import Game.Topics.StructureIsomorphisms

open Set

World "StructureIsomorphisms"
Level 3
Title "全単射の情報を取り出す"

Introduction "
左逆と右逆がそろうと、元の写像について何が分かりましたか。

`TextII.shiftEquiv : ℤ ≃ ℤ` は第1・2問の写像と逆写像、二つの合成の等式をまとめたものです。
"

/-- 全単射の情報を取り出す。 -/
Statement : Function.Bijective TextII.shiftEquiv := by
  Hint "全単射の条件を単射性と全射性に分けましょう。"
  Hint (hidden := true) "入力例　`constructor`"
  constructor
  Hint "左逆があることから得られる性質を `.injective` で取り出します。"
  Hint (hidden := true) "入力例　`exact TextII.shiftEquiv.injective`"
  exact TextII.shiftEquiv.injective
  Hint "右逆があることから得られる性質を `.surjective` で取り出します。"
  Hint (hidden := true) "入力例　`exact TextII.shiftEquiv.surjective`"
  exact TextII.shiftEquiv.surjective

NewDefinition TextII.shiftEquiv
NewTheorem TextII.shiftRightInv

Conclusion "
### 証明を振り返る
左逆を作用させれば入力の一致が分かり、右逆を使えば原像が見つかります。`≃` のデータから、どちらの証明も取り出せます。
"
