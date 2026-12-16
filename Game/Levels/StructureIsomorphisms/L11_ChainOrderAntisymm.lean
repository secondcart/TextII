import Game.Topics.StructureIsomorphisms

open Set

World "StructureIsomorphisms"
Level 11
Title "二元の鎖の反対称性"

Introduction "
順序を保つことは、入力での比較から出力での比較を導くことです。逆に出力から入力へ戻るには何が必要か、半順序と全順序を比べます。

途中で `false = true` が分かると、どの条件に使えるでしょうか。
"

/-- 二元の鎖の反対称性。 -/
Statement : TextII.RelAntisymm TextII.chainOrder := by
  Hint (strict := true) "両方向の関係を仮定します。"
  Hint (hidden := true) (strict := true) "入力例　`intro x y hxy hyx`"
  intro x y hxy hyx
  Hint (strict := true) "最初の関係を分けます。"
  Hint (hidden := true) (strict := true) "入力例　`rcases {hxy} with he | ⟨hx, hy⟩`"
  rcases hxy with he | ⟨hx, hy⟩
  Hint (strict := true) "目標は `{x} = {y}` です。等号なら直ちに終わります。"
  Hint (hidden := true) (strict := true) "入力例　`exact {he}`"
  exact he
  Hint (strict := true) "逆方向の関係を分けます。"
  Hint (hidden := true) (strict := true) "入力例　`rcases {hyx} with he | ⟨hyf, hxt⟩`"
  rcases hyx with he | ⟨hyf, hxt⟩
  Hint (strict := true) "目標は `{x} = {y}` です。逆向きの等号を反転します。"
  Hint (hidden := true) (strict := true) "入力例　`exact {he}.symm`"
  exact he.symm
  Hint (strict := true) "xがfalseかつtrueになることに矛盾します。"
  Hint (hidden := true) (strict := true) "入力例　`have hbad : false = true := {hx}.symm.trans {hxt}`"
  have hbad : false = true := hx.symm.trans hxt
  Hint (strict := true) "異なる真理値の等号は不可能です。"
  Hint (hidden := true) (strict := true) "入力例　`cases {hbad}`"
  cases hbad

NewTheorem TextII.chainOrderRefl

Conclusion "
### 証明を振り返る
異なる二元の間で許されるのは false から true への向きだけです。両方向に比較できたなら、二元は等しいと分かります。
"
