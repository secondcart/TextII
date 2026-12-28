import Game.Topics.Quantifiers

World "Quantifiers"
Level 15
Title "空集合についての存在命題"

Introduction "
第14問では、空集合のすべての元が条件 P を満たすと示せました。では、P を満たす元が空集合に一つでもあると言えるでしょうか。条件 P の内容と、元が所属する範囲を分けて考えます。
"

/-- 空集合についての存在命題。 -/
Statement {α : Type*} (P : α → Prop) : ¬ (∃ x ∈ (∅ : Set α), P x) := by
  Hint "空集合に P を満たす元が存在すると仮定します。"
  Hint (hidden := true) "入力例　`intro h`"
  intro h
  Hint "証人と二つの条件を取り出します。すでに所属のところで問題が起きます。"
  Hint (hidden := true) "入力例　`rcases {h} with ⟨x, hx, hp⟩`"
  rcases h with ⟨x, hx, hp⟩
  Hint "空集合の所属条件を定義に戻すと、偽という命題になります。"
  Hint (hidden := true) "入力例　`change False at {hx}`"
  change False at hx
  Hint "P の内容にかかわらず、空集合に属するという仮定だけで矛盾です。"
  Hint (hidden := true) "入力例　`exact {hx}`"
  exact hx

Conclusion "
### 紙の証明
条件を満たす元が存在すると仮定します。その証人 `x` は空集合に属するはずですが、空集合には元がありません。`P x` の内容を調べるまでもなく、所属条件だけで矛盾します。
"
