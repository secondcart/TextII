import Game.Topics.StructureIsomorphisms

open Set

World "StructureIsomorphisms"
Level 13
Title "半順序の反例：正方向は順序を保つ"

Introduction "
順序を保つことは、入力での比較から出力での比較を導くことです。逆に出力から入力へ戻るには何が必要か、半順序と全順序を比べます。

二元と元の関係を取ります。
"

/-- 半順序の反例：正方向は順序を保つ。 -/
Statement : TextII.RelPreserving TextII.eqOrder TextII.chainOrder (fun x => x) := by
  Hint (strict := true) "二元と元の関係を取ります。"
  Hint (hidden := true) (strict := true) "入力例　`intro x y hxy`"
  intro x y hxy
  Hint (strict := true) "等号の場合です。"
  Hint (hidden := true) (strict := true) "入力例　`exact Or.inl {hxy}`"
  exact Or.inl hxy

NewDefinition TextII.RelPreserving
NewTheorem TextII.chainOrderTrans

Conclusion "
### 証明を振り返る
等号だけの順序で比較できる二元は同じ値です。恒等写像で二元の鎖へ移した後にも等しいので、順序は保たれます。
"
