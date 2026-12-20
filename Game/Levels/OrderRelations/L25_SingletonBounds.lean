import Game.Topics.OrderRelations

World "OrderRelations"
Level 25
Title "二つの一点集合の上界"

Introduction "
包含順序で、二つの一点集合を元とする `TextII.singletons12 = {{1}, {2}}` を考えます。上界の候補 U は `Set ℕ` 全体から選びます。U に 1 と 2 のほかの自然数が入っていてもよいでしょうか。

二元集合への所属は二つの等号の選言に直せます。`Or.inl rfl` は `left` の後に `rfl` とするのと同じで、最初の元の所属を示します。二番目には `Or.inr rfl` を使います。
"

/-- 二つの一点集合の上界。 -/
Statement (U : Set ℕ) : TextII.Upper (fun S T : Set ℕ => S ⊆ T) TextII.singletons12 U ↔ (1 ∈ U ∧ 2 ∈ U) := by
  Hint "同値を二方向に分けます。"
  Hint (hidden := true) "入力例　`constructor`"
  constructor
  Hint "{U} が上界だと仮定します。"
  Hint (hidden := true) "入力例　`intro h`"
  intro h
  Hint (strict := true) "上界の条件を最初の一点集合に適用します。`Or.inl rfl` で左の候補に一致することを伝えます。"
  Hint (hidden := true) (strict := true) "入力例　`have h1 : (\{1} : Set ℕ) ⊆ {U} := {h} \{1} (Or.inl rfl)`"
  have h1 : ({1} : Set ℕ) ⊆ U := h {1} (Or.inl rfl)
  Hint (strict := true) "今度は二番目の一点集合を使います。右の候補への所属を渡すと、どんな包含が得られますか。"
  Hint (hidden := true) (strict := true) "入力例　`have h2 : (\{2} : Set ℕ) ⊆ {U} := {h} \{2} (Or.inr rfl)`"
  have h2 : ({2} : Set ℕ) ⊆ U := h {2} (Or.inr rfl)
  Hint "1 と 2 の所属を個別に示します。"
  Hint (hidden := true) "入力例　`constructor`"
  constructor
  Hint "一つ目の包含に、1 が自分の一点集合に属する証明を渡しましょう。"
  Hint (hidden := true) "入力例　`exact {h1} (Set.mem_singleton_iff.mpr rfl)`"
  exact h1 (Set.mem_singleton_iff.mpr rfl)
  Hint "二つ目の包含に、2 が自分の一点集合に属する証明を渡しましょう。"
  Hint (hidden := true) "入力例　`exact {h2} (Set.mem_singleton_iff.mpr rfl)`"
  exact h2 (Set.mem_singleton_iff.mpr rfl)
  Hint "二つの所属を仮定し、任意の一点集合の元を取ります。"
  Hint (hidden := true) "入力例　`intro h S hS x hx`"
  intro h S hS x hx
  Hint "二つの候補に場合分けします。"
  Hint (hidden := true) "入力例　`rcases {hS} with heq | heq`"
  rcases hS with heq | heq
  Hint "一つ目の一点集合に置き換えます。"
  Hint (hidden := true) "入力例　`subst {S}`"
  subst S
  Hint (strict := true) "今は 1 だけを含む集合の場合です。{x} の所属を等号に直せば、仮定の左側を使えます。"
  Hint (hidden := true) (strict := true) "入力例　`have he : {x} = 1 := Set.mem_singleton_iff.mp {hx}`"
  have he : x = 1 := Set.mem_singleton_iff.mp hx
  Hint "{x} を 1 に置き換えます。"
  Hint (hidden := true) "入力例　`subst {x}`"
  subst x
  Hint "目標は `1 ∈ {U}` です。仮定から所属を得ます。"
  Hint (hidden := true) "入力例　`exact {h}.1`"
  exact h.1
  Hint "二つ目の一点集合に置き換えます。"
  Hint (hidden := true) "入力例　`subst {S}`"
  subst S
  Hint (strict := true) "今は 2 だけを含む集合の場合です。{x} がどの数に等しいかを所属から取り出しましょう。"
  Hint (hidden := true) (strict := true) "入力例　`have he : {x} = 2 := Set.mem_singleton_iff.mp {hx}`"
  have he : x = 2 := Set.mem_singleton_iff.mp hx
  Hint "{x} を 2 に置き換えます。"
  Hint (hidden := true) "入力例　`subst {x}`"
  subst x
  Hint "目標は `2 ∈ {U}` です。仮定から所属を得ます。"
  Hint (hidden := true) "入力例　`exact {h}.2`"
  exact h.2

NewDefinition TextII.singletons12

Conclusion "
### 証明を振り返る
U が上界なら `{1} ⊆ U` かつ `{2} ⊆ U` なので、1 と 2 がともに U に属します。逆にこの二数を含めば両方の一点集合を含みます。ほかの自然数がいくつ入っていてもよく、例えば自然数全体も上界です。
"
