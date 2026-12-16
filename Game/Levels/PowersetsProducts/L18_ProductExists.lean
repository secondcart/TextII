import Game.Topics.PowersetsProducts

World "PowersetsProducts"
Level 18
Title "直積と存在量化"

Introduction "
直積の元 z は A の元 a と B の元 b から作られた順序対である、と表現できます。
"

/-- 直積と存在量化。 -/
Statement {α β : Type*} (A : Set α) (B : Set β) (z : α × β) : z ∈ Set.prod A B ↔ ∃ a ∈ A, ∃ b ∈ B, z = (a, b) := by
  Hint (strict := true) "同値を二方向に分けます。最初は `{z} ∈ {A}.prod {B} → ∃ a ∈ {A}, ∃ b ∈ {B}, {z} = (a, b)` です。"
  Hint (hidden := true) (strict := true) "入力例　`constructor`"
  constructor
  Hint (strict := true) "{z} が直積に属すると仮定します。"
  Hint (hidden := true) (strict := true) "入力例　`intro hz`"
  intro hz
  Hint (strict := true) "順序対 {z} 自体を成分 a と b に分解します。"
  Hint (hidden := true) (strict := true) "入力例　`rcases {z} with ⟨a, b⟩`"
  rcases z with ⟨a, b⟩
  Hint (strict := true) "{a} とその所属、{b} とその所属、順序対の等号を順に与えます。"
  Hint (hidden := true) (strict := true) "入力例　`exact ⟨{a}, {hz}.1, {b}, {hz}.2, rfl⟩`"
  exact ⟨a, hz.1, b, hz.2, rfl⟩
  Hint (strict := true) "逆方向では二つの元の存在と等号が仮定です。"
  Hint (hidden := true) (strict := true) "入力例　`intro h`"
  intro h
  Hint (strict := true) "存在量化と連言を分解して成分と所属の証明を取り出します。"
  Hint (hidden := true) (strict := true) "入力例　`rcases {h} with ⟨a, ha, b, hb, heq⟩`"
  rcases h with ⟨a, ha, b, hb, heq⟩
  Hint (strict := true) "{z} を順序対 ({a}, {b}) に置き換えます。"
  Hint (hidden := true) (strict := true) "入力例　`subst {z}`"
  subst z
  Hint (strict := true) "二つの所属条件を組み立てます。"
  Hint (hidden := true) (strict := true) "入力例　`exact ⟨{ha}, {hb}⟩`"
  exact ⟨ha, hb⟩

Conclusion "
### 証明を振り返る
直積に入る z からは二つの成分を取り出せます。逆に条件を満たす a と b で z = (a, b) と書ければ、z は直積の元です。
"
