import Game.Topics.Sets

World "Sets"
Level 5
Title "外延性：要素の順序は関係ない"

Introduction "
集合の等号は要素が一致することを意味します。`ext x` は任意の整数 x の所属条件が同値であるというゴールに変えます。選言は右結合です。
"

/-- 外延性：要素の順序は関係ない。 -/
Statement : ({1, 2, 3} : Set ℤ) = {3, 2, 1} := by
  Hint (strict := true) "列挙順が違っても、任意の整数が左右に入る条件が同じなら集合は等しくなります。"
  Hint (hidden := true) (strict := true) "入力例　`ext x`"
  ext x
  Hint (strict := true) "集合に入る条件を展開して、1、2、3 との等号がどの順に並ぶか見ます。"
  Hint (hidden := true) (strict := true) "入力例　`simp only [Set.mem_insert_iff, Set.mem_singleton_iff]`"
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
  Hint (strict := true) "どちらから出発しても相手側の候補を選べることを示します。"
  Hint (hidden := true) (strict := true) "入力例　`constructor`"
  constructor
  Hint (strict := true) "最初は 1、2、3 の順で並んだ選言を仮定します。"
  Hint (hidden := true) (strict := true) "入力例　`intro h`"
  intro h
  Hint (strict := true) "元が 1、2、3 のどれかで、右辺で選ぶ位置が変わります。"
  Hint (hidden := true) (strict := true) "入力例　`rcases {h} with h1 | h2 | h3`"
  rcases h with h1 | h2 | h3
  Hint (strict := true) "1 は右辺の最後です。外側でも内側でも右へ進みます。"
  Hint (hidden := true) (strict := true) "入力例　`exact Or.inr (Or.inr {h1})`"
  exact Or.inr (Or.inr h1)
  Hint (strict := true) "2 は右辺の中央です。外側は右、内側は左です。"
  Hint (hidden := true) (strict := true) "入力例　`exact Or.inr (Or.inl {h2})`"
  exact Or.inr (Or.inl h2)
  Hint (strict := true) "3 は右辺の先頭なので、外側の左だけを選べます。"
  Hint (hidden := true) (strict := true) "入力例　`exact Or.inl {h3}`"
  exact Or.inl h3
  Hint (strict := true) "逆方向では、3、2、1 の順で与えられた候補から始めます。"
  Hint (hidden := true) (strict := true) "入力例　`intro h`"
  intro h
  Hint (strict := true) "今度は 3 の場合から順に、三つに分けます。"
  Hint (hidden := true) (strict := true) "入力例　`rcases {h} with h3 | h2 | h1`"
  rcases h with h3 | h2 | h1
  Hint (strict := true) "3 は元の並びでは三番目です。右の中の右を選びます。"
  Hint (hidden := true) (strict := true) "入力例　`exact Or.inr (Or.inr {h3})`"
  exact Or.inr (Or.inr h3)
  Hint (strict := true) "2 は順序を逆にしても真ん中です。右の中の左です。"
  Hint (hidden := true) (strict := true) "入力例　`exact Or.inr (Or.inl {h2})`"
  exact Or.inr (Or.inl h2)
  Hint (strict := true) "1 は元の並びの先頭です。左側を選んで等式を渡します。"
  Hint (hidden := true) (strict := true) "入力例　`exact Or.inl {h1}`"
  exact Or.inl h1

NewTactic ext
NewTheorem Set.mem_insert_iff Set.mem_singleton_iff Set.ext

Conclusion "
### 証明を振り返る
左右のどちらに属する場合も、元は 1、2、3 のどれかです。列挙順を変えると選言の並びは変わりますが、所属できる元は変わりません。
"
