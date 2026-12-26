import Game.Topics.CantorTheorem

open Set

universe cantorU

World "CantorTheorem"
Level 7
Title "対角集合は写像の値域に入らない"

Introduction "
第6問では一行ずつ違いを示しました。これを「表のどこにもこの集合がない」と、値域 `Set.range f` を使ってどう言い表せますか。

値域の元は部分集合です。`D ∈ Set.range f` は、ある入力 `a` で `f a = D` になるという意味です。
"

/-- 対角集合は写像の値域に入らない。 -/
Statement {α : Type*} (f : α → Set α) : TextII.cantorDiagonal f ∉ Set.range f := by
  Hint "対角集合が値域に入ったと仮定し、どこかの行に現れると考えましょう。"
  Hint (hidden := true) "入力例　`intro h`"
  intro h
  Hint "{h} から行番号と、その行が対角集合に等しいという証明を取り出します。"
  Hint (hidden := true) "入力例　`rcases {h} with ⟨a, ha⟩`"
  rcases h with ⟨a, ha⟩
  Hint "第6問の不等式と {ha} では左右が逆です。等式の向きをそろえましょう。"
  Hint (hidden := true) "入力例　`exact TextII.cantorDiagonalNe {f} {a} {ha}.symm`"
  exact TextII.cantorDiagonalNe f a ha.symm

NewTheorem TextII.cantorDiagonalNe

Conclusion "
### 証明を振り返る
`D` が値域に入れば、それを出力する `a` が存在します。しかし第6問より `D ≠ f a` です。等式 `f a = D` の向きを入れ替えると、この不一致に直接反します。
"
