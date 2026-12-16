import Game.Topics.Sets

World "Sets"
Level 22
Title "一点集合は部分集合"

Introduction "
一点集合は A の元ではありませんが、その唯一の元である数1は A の元です。所属と包含を区別します。
"

/-- 一点集合は部分集合。 -/
Statement : ({TextII.Obj.num 1} : Set TextII.Obj) ⊆ TextII.mixedA := by
  Hint (strict := true) "左側から元を一つ取ります。目標はその元が mixedA に属することです。"
  Hint (hidden := true) (strict := true) "入力例　`intro x hx`"
  intro x hx
  Hint (strict := true) "左側の一元集合に入るという条件を、数 1 の符号との等号に直します。"
  Hint (hidden := true) (strict := true) "入力例　`rw [Set.mem_singleton_iff] at {hx}`"
  rw [Set.mem_singleton_iff] at hx
  Hint (strict := true) "その等号で元を数 1 の符号に置き換えましょう。"
  Hint (hidden := true) (strict := true) "入力例　`subst {x}`"
  subst x
  Hint (strict := true) "mixedA の列挙に、置き換えた対象があるか確認します。"
  Hint (hidden := true) (strict := true) "入力例　`simp [TextII.mixedA]`"
  simp [TextII.mixedA]

Conclusion "
### 紙の証明
一点集合の任意の元 x を取ると、x は数 1 の記号に等しくなります。1 の記号は元の集合に属するので、x も属します。この包含は一点集合の記号そのものの所属とは別の主張です。
"
