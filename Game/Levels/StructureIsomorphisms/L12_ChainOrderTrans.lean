import Game.Topics.StructureIsomorphisms

open Set

World "StructureIsomorphisms"
Level 12
Title "二元の鎖の推移性"

Introduction "
順序を保つことは、入力での比較から出力での比較を導くことです。逆に出力から入力へ戻るには何が必要か、半順序と全順序を比べます。

最初の関係を場合分けします。
"

/-- 二元の鎖の推移性。 -/
Statement : TextII.RelTrans TextII.chainOrder := by
  Hint "三つの元と二つの関係を仮定します。"
  Hint (hidden := true) "入力例　`intro x y z hxy hyz`"
  intro x y z hxy hyz
  Hint "最初の関係を場合分けします。"
  Hint (hidden := true) "入力例　`rcases {hxy} with he | ⟨hx, hy⟩`"
  rcases hxy with he | ⟨hx, hy⟩
  Hint "等しい元を置き換えます。"
  Hint (hidden := true) "入力例　`subst {x}`"
  subst x
  Hint "目標は `TextII.chainOrder {y} {z}` です。残った関係は仮定です。"
  Hint (hidden := true) "入力例　`exact {hyz}`"
  exact hyz
  Hint "第二の関係も場合分けします。"
  Hint (hidden := true) "入力例　`rcases {hyz} with he | ⟨hyf, hz⟩`"
  rcases hyz with he | ⟨hyf, hz⟩
  Hint "最後の元を置き換えます。"
  Hint (hidden := true) "入力例　`subst {z}`"
  subst z
  Hint (strict := true) "`false`から`true`への関係です。"
  Hint (hidden := true) (strict := true) "入力例　`exact Or.inr ⟨{hx}, {hy}⟩`"
  exact Or.inr ⟨hx, hy⟩
  Hint (strict := true) "中間の元が`true`と`false`の両方になる矛盾です。"
  Hint (hidden := true) (strict := true) "入力例　`have hbad : true = false := {hy}.symm.trans {hyf}`"
  have hbad : true = false := hy.symm.trans hyf
  Hint "異なる真理値の等号は不可能です。"
  Hint (hidden := true) "入力例　`cases {hbad}`"
  cases hbad

NewTheorem TextII.chainOrderAntisymm

Conclusion "
### 証明を振り返る
二回続けて狭い意味で増えるには三つの異なる値が必要です。二元の鎖では少なくとも一方が等号となり、両端の比較が従います。
"
