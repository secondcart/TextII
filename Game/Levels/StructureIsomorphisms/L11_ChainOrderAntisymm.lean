import Game.Topics.StructureIsomorphisms

open Set

World "StructureIsomorphisms"
Level 11
Title "二元の鎖の反対称性"

Introduction "
第10問で加えた比較を逆にもたどれるとしたら、反対称性はどうなるでしょうか。
"

/-- 二元の鎖の反対称性。 -/
Statement : TextII.RelAntisymm TextII.chainOrder := by
  Hint "二元と両向きの比較を仮定します。"
  Hint (hidden := true) "入力例　`intro x y hxy hyx`"
  intro x y hxy hyx
  Hint "行きの比較を等号の場合と、追加した比較の場合に分けます。"
  Hint (hidden := true) "入力例　`rcases {hxy} with he | ⟨hx, hy⟩`"
  rcases hxy with he | ⟨hx, hy⟩
  Hint "等号なら、そのまま結論が得られます。"
  Hint (hidden := true) "入力例　`exact {he}`"
  exact he
  Hint "帰りの比較にも同じ二通りがあります。"
  Hint (hidden := true) "入力例　`rcases {hyx} with he | ⟨hyf, hxt⟩`"
  rcases hyx with he | ⟨hyf, hxt⟩
  Hint "帰りの等号は、向きを直して使いましょう。"
  Hint (hidden := true) "入力例　`exact {he}.symm`"
  exact he.symm
  Hint (strict := true) "両方が追加した比較なら、最初の元はどの二つの値に等しくなりますか。"
  Hint (hidden := true) (strict := true) "入力例　`have hbad : false = true := {hx}.symm.trans {hxt}`"
  have hbad : false = true := hx.symm.trans hxt
  Hint "`Bool` の異なる値の等号を場合分けして矛盾を取り出します。"
  Hint (hidden := true) "入力例　`cases {hbad}`"
  cases hbad

NewTheorem TextII.chainOrderRefl

Conclusion "
### 証明を振り返る
追加した比較は一方向だけです。行きも帰りもこの比較なら `false = true` になってしまうので、両向きに比較できるときは二元が等しくなります。
"
