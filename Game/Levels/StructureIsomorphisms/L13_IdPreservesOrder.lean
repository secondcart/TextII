import Game.Topics.StructureIsomorphisms

open Set

World "StructureIsomorphisms"
Level 13
Title "等号だけの順序から鎖への恒等写像"

Introduction "
等号だけの順序から二元の鎖へ、各元をそのまま送ります。出発側で比較できた組は移った先でも比較できますか。

`TextII.RelPreserving r s f` は、`r x y` から `s (f x) (f y)` が従うという条件です。`id` は恒等写像です。
"

/-- 等号だけの順序から鎖への恒等写像。 -/
Statement : TextII.RelPreserving TextII.eqOrder TextII.chainOrder id := by
  Hint "二元と、等号だけの順序での比較を受け取りましょう。"
  Hint (hidden := true) "入力例　`intro x y hxy`"
  intro x y hxy
  Hint "`id` は値を変えません。元の等号は、鎖の定義のどちらに入りますか。"
  Hint (hidden := true) "入力例　`exact Or.inl {hxy}`"
  exact Or.inl hxy

NewDefinition TextII.RelPreserving
NewTheorem TextII.chainOrderTrans

Conclusion "
### 証明を振り返る
出発側の比較はすべて等号なので、鎖の中にもあります。恒等写像はこの向きに順序を保ちます。
"
