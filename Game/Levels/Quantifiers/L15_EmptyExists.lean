import Game.Topics.Quantifiers

World "Quantifiers"
Level 15
Title "空集合についての存在命題"

Introduction "
空集合に条件を満たす元があると仮定します。所属だけで矛盾が得られます。

否定の中身を仮定したとき、どの事実と両立しなくなるかを探してください。
"

/-- 空集合についての存在命題。 -/
Statement {α : Type*} (P : α → Prop) : ¬ (∃ x ∈ (∅ : Set α), P x) := by
  Hint (strict := true) "空集合に P を満たす元が存在すると仮定します。"
  Hint (hidden := true) (strict := true) "入力例　`intro h`"
  intro h
  Hint (strict := true) "証人と二つの条件を取り出します。すでに所属のところで問題が起きます。"
  Hint (hidden := true) (strict := true) "入力例　`rcases {h} with ⟨x, hx, hp⟩`"
  rcases h with ⟨x, hx, hp⟩
  Hint (strict := true) "空集合の所属条件を定義に戻すと、偽という命題になります。"
  Hint (hidden := true) (strict := true) "入力例　`change False at {hx}`"
  change False at hx
  Hint (strict := true) "P の内容にかかわらず、空集合に属するという仮定だけで矛盾です。"
  Hint (hidden := true) (strict := true) "入力例　`exact {hx}`"
  exact hx

Conclusion "
### 紙の証明
そのような元が存在すると仮定すると、証人 x は空集合に属さなければならない。これは空集合の定義に反する。P の具体的な内容を調べる必要はない。
"
