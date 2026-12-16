import Game.Topics.OrderRelations

World "OrderRelations"
Level 18
Title "真部分集合全体に最大元はない"

Introduction "
包含関係で集合を比べます。元をちょうど一つだけ除いた集合に、さらに元を加える余地があるかを考えてみましょう。

X に異なる二元がある場合、真部分集合全体に最大元は存在しません。 X3 に適用できます。
"

/-- 真部分集合全体に最大元はない。 -/
Statement {α : Type*} (X : Set α) (a b : α) (ha : a ∈ X) (hb : b ∈ X) (hne : a ≠ b) : ¬ ∃ m, TextII.GreatestIn (fun S T : Set α => S ⊆ T) (TextII.properSets X) m := by
  Hint (strict := true) "最大元があると仮定します。"
  Hint (hidden := true) (strict := true) "入力例　`intro h`"
  intro h
  Hint (strict := true) "最大元 m とその性質を取り出します。"
  Hint (hidden := true) (strict := true) "入力例　`rcases {h} with ⟨m, hm⟩`"
  rcases h with ⟨m, hm⟩
  Hint (strict := true) "二つの真部分集合の共通上界が存在しない定理を使います。"
  Hint (hidden := true) (strict := true) "入力例　`apply TextII.noUpperOmissions {X} {a} {b} {hne}`"
  apply TextII.noUpperOmissions X a b hne
  Hint (strict := true) "最大元 {m} を上界候補にします。"
  Hint (hidden := true) (strict := true) "入力例　`refine ⟨{m}, {hm}.1, ?_, ?_⟩`"
  refine ⟨m, hm.1, ?_, ?_⟩
  Hint (strict := true) "{a} を除いた集合は最大元に含まれます。"
  Hint (hidden := true) (strict := true) "入力例　`exact {hm}.2 _ (TextII.omitProper {X} {a} {ha})`"
  exact hm.2 _ (TextII.omitProper X a ha)
  Hint (strict := true) "{b} を除いた集合も最大元に含まれます。"
  Hint (hidden := true) (strict := true) "入力例　`exact {hm}.2 _ (TextII.omitProper {X} {b} {hb})`"
  exact hm.2 _ (TextII.omitProper X b hb)

NewTheorem TextII.noUpperOmissions

Conclusion "
### 紙の証明
異なる二元 a,b を取ります。最大の真部分集合があれば、a を除いた集合と b を除いた集合の両方を含みます。その和集合は全体なので、最大の候補が真部分集合であることに矛盾します。
"
