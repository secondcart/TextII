import Game.Topics.OrderRelations

World "OrderRelations"
Level 18
Title "例12.3：真部分集合全体に最大元はない"

Introduction "X に異なる二元がある場合、真部分集合全体に最大元は存在しません。教科書の X3 に適用できます。"

/-- 例12.3：真部分集合全体に最大元はない。表示された命題を証明してください。 -/
Statement {α : Type*} (X : Set α) (a b : α) (ha : a ∈ X) (hb : b ∈ X) (hne : a ≠ b) : ¬ ∃ m, TextII.GreatestIn (fun S T : Set α => S ⊆ T) (TextII.properSets X) m := by
  Hint "最大元があると仮定します。"
  Hint (hidden := true) "入力例：`intro h`。変数名は画面に合わせてください。"
  intro h
  Hint "最大元 m とその性質を取り出します。"
  Hint (hidden := true) "入力例：`rcases h with ⟨m, hm⟩`。変数名は画面に合わせてください。"
  rcases h with ⟨m, hm⟩
  Hint "二つの真部分集合の共通上界が存在しない定理を使います。"
  Hint (hidden := true) "入力例：`apply TextII.noUpperOmissions X a b hne`。変数名は画面に合わせてください。"
  apply TextII.noUpperOmissions X a b hne
  Hint "最大元 m を上界候補にします。"
  Hint (hidden := true) "入力例：`refine ⟨m, hm.1, ?_, ?_⟩`。変数名は画面に合わせてください。"
  refine ⟨m, hm.1, ?_, ?_⟩
  Hint "a を除いた集合は最大元に含まれます。"
  Hint (hidden := true) "入力例：`exact hm.2 _ (TextII.omitProper X a ha)`。変数名は画面に合わせてください。"
  exact hm.2 _ (TextII.omitProper X a ha)
  Hint "b を除いた集合も最大元に含まれます。"
  Hint (hidden := true) "入力例：`exact hm.2 _ (TextII.omitProper X b hb)`。変数名は画面に合わせてください。"
  exact hm.2 _ (TextII.omitProper X b hb)

NewTheorem TextII.noUpperOmissions

Conclusion "極大元が存在しても最大元が存在するとは限りません。\n\n### 証明の流れとLeanの対応\n1. 仮定を置くか、任意の対象を固定する。 最大元があると仮定します。 Lean：`intro h`\n2. 仮定を分解し、必要な証人や条件を取り出す。 最大元 m とその性質を取り出します。 Lean：`rcases h with ⟨m, hm⟩`\n3. 結論を導く定理の前提を新たな目標とする。 二つの真部分集合の共通上界が存在しない定理を使います。 Lean：`apply TextII.noUpperOmissions X a b hne`\n4. 現在のゴールに対応する証明操作を行う。 最大元 m を上界候補にします。 Lean：`refine ⟨m, hm.1, ?_, ?_⟩`\n5. 得られた証明を現在の結論に適用する。 a を除いた集合は最大元に含まれます。 Lean：`exact hm.2 _ (TextII.omitProper X a ha)`\n6. 得られた証明を現在の結論に適用する。 b を除いた集合も最大元に含まれます。 Lean：`exact hm.2 _ (TextII.omitProper X b hb)`"
