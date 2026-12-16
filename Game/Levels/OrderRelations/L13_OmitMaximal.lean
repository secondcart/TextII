import Game.Topics.OrderRelations

World "OrderRelations"
Level 13
Title "一点を除いた真部分集合は極大"

Introduction "真部分集合をさらに大きくすると、除いた元を加えることになり X 自身になってしまいます。"

/-- 一点を除いた真部分集合は極大。表示された命題を証明してください。 -/
Statement {α : Type*} (X : Set α) (a : α) (ha : a ∈ X) : TextII.MaximalIn (fun S T : Set α => S ⊆ T) (TextII.properSets X) (X \ {a}) := by
  Hint "任意の元と a の等号で場合分けします。"
  Hint (hidden := true) "入力例：`classical`。変数名は画面に合わせてください。"
  classical
  Hint "先ほどの真部分集合性を再利用します。"
  Hint (hidden := true) "入力例：`refine ⟨TextII.omitProper X a ha, ?_⟩`。変数名は画面に合わせてください。"
  refine ⟨TextII.omitProper X a ha, ?_⟩
  Hint "真に大きい真部分集合 T があると仮定します。"
  Hint (hidden := true) "入力例：`intro h`。変数名は画面に合わせてください。"
  intro h
  Hint "T と真部分集合性・包含・非等号を取り出します。"
  Hint (hidden := true) "入力例：`rcases h with ⟨T, hT, hsub, hne⟩`。変数名は画面に合わせてください。"
  rcases h with ⟨T, hT, hsub, hne⟩
  Hint "T が X の真部分集合である条件を展開します。"
  Hint (hidden := true) "入力例：`change T ⊆ X ∧ T ≠ X at hT`。変数名は画面に合わせてください。"
  change T ⊆ X ∧ T ≠ X at hT
  Hint "差集合と T の等号を示せば矛盾します。"
  Hint (hidden := true) "入力例：`apply hne`。変数名は画面に合わせてください。"
  apply hne
  Hint "逆向きの包含を示します。"
  Hint (hidden := true) "入力例：`apply Set.Subset.antisymm hsub`。変数名は画面に合わせてください。"
  apply Set.Subset.antisymm hsub
  Hint "T の任意の元を取ります。"
  Hint (hidden := true) "入力例：`intro x hx`。変数名は画面に合わせてください。"
  intro x hx
  Hint "差集合の所属条件を展開します。"
  Hint (hidden := true) "入力例：`change x ∈ X ∧ x ∉ (\\{a} : Set α)`。変数名は画面に合わせてください。"
  change x ∈ X ∧ x ∉ ({a} : Set α)
  Hint "T は X の部分集合なので第一条件が成立します。"
  Hint (hidden := true) "入力例：`refine ⟨hT.1 hx, ?_⟩`。変数名は画面に合わせてください。"
  refine ⟨hT.1 hx, ?_⟩
  Hint "x が a の一点集合に属すると仮定します。"
  Hint (hidden := true) "入力例：`intro hxa`。変数名は画面に合わせてください。"
  intro hxa
  Hint (strict := true) "一点集合への所属を等号にします。"
  Hint (hidden := true) "入力例：`have heq : x = a := Set.mem_singleton_iff.mp hxa`。変数名は画面に合わせてください。"
  have heq : x = a := Set.mem_singleton_iff.mp hxa
  Hint "x を a に置き換えます。"
  Hint (hidden := true) "入力例：`subst x`。変数名は画面に合わせてください。"
  subst x
  Hint "T = X を示せば矛盾です。"
  Hint (hidden := true) "入力例：`apply hT.2`。変数名は画面に合わせてください。"
  apply hT.2
  Hint "X が T に含まれることを示します。"
  Hint (hidden := true) "入力例：`apply Set.Subset.antisymm hT.1`。変数名は画面に合わせてください。"
  apply Set.Subset.antisymm hT.1
  Hint "X の任意の元を取ります。"
  Hint (hidden := true) "入力例：`intro y hy`。変数名は画面に合わせてください。"
  intro y hy
  Hint (strict := true) "除いた元 a かどうかで場合分けします。"
  Hint (hidden := true) "入力例：`by_cases hyEq : y = a`。変数名は画面に合わせてください。"
  by_cases hyEq : y = a
  Hint "y が a の場合に置き換えます。"
  Hint (hidden := true) "入力例：`subst y`。変数名は画面に合わせてください。"
  subst y
  Hint "a は T に属するという仮定があります。"
  Hint (hidden := true) "入力例：`exact hx`。変数名は画面に合わせてください。"
  exact hx
  Hint "a でなければ差集合から T への包含を使います。"
  Hint (hidden := true) "入力例：`apply hsub`。変数名は画面に合わせてください。"
  apply hsub
  Hint "X への所属と一点集合への非所属を組み合わせます。"
  Hint (hidden := true) "入力例：`exact ⟨hy, fun h => hyEq (Set.mem_singleton_iff.mp h)⟩`。変数名は画面に合わせてください。"
  exact ⟨hy, fun h => hyEq (Set.mem_singleton_iff.mp h)⟩

NewTheorem TextII.omitProper

Conclusion "具体例の三つの極大元を一つの一般定理から得られます。\n\n### 証明の流れとLeanの対応\n1. 古典論理の決定可能性を利用できるようにする。 任意の元と a の等号で場合分けします。 Lean：`classical`\n2. 現在のゴールに対応する証明操作を行う。 先ほどの真部分集合性を再利用します。 Lean：`refine ⟨TextII.omitProper X a ha, ?_⟩`\n3. 仮定を置くか、任意の対象を固定する。 真に大きい真部分集合 T があると仮定します。 Lean：`intro h`\n4. 仮定を分解し、必要な証人や条件を取り出す。 T と真部分集合性・包含・非等号を取り出します。 Lean：`rcases h with ⟨T, hT, hsub, hne⟩`\n5. 定義上等しい具体的な式に読み替える。 T が X の真部分集合である条件を展開します。 Lean：`change T ⊆ X ∧ T ≠ X at hT`\n6. 結論を導く定理の前提を新たな目標とする。 差集合と T の等号を示せば矛盾します。 Lean：`apply hne`\n7. 結論を導く定理の前提を新たな目標とする。 逆向きの包含を示します。 Lean：`apply Set.Subset.antisymm hsub`\n8. 仮定を置くか、任意の対象を固定する。 T の任意の元を取ります。 Lean：`intro x hx`\n9. 定義上等しい具体的な式に読み替える。 差集合の所属条件を展開します。 Lean：`change x ∈ X ∧ x ∉ ({a} : Set α)`\n10. 現在のゴールに対応する証明操作を行う。 T は X の部分集合なので第一条件が成立します。 Lean：`refine ⟨hT.1 hx, ?_⟩`\n11. 仮定を置くか、任意の対象を固定する。 x が a の一点集合に属すると仮定します。 Lean：`intro hxa`\n12. 後で利用する中間結果を証明する。 一点集合への所属を等号にします。 Lean：`have heq : x = a := Set.mem_singleton_iff.mp hxa`\n13. 等しい対象を置き換える。 x を a に置き換えます。 Lean：`subst x`\n14. 結論を導く定理の前提を新たな目標とする。 T = X を示せば矛盾です。 Lean：`apply hT.2`\n15. 結論を導く定理の前提を新たな目標とする。 X が T に含まれることを示します。 Lean：`apply Set.Subset.antisymm hT.1`\n16. 仮定を置くか、任意の対象を固定する。 X の任意の元を取ります。 Lean：`intro y hy`\n17. 命題の真偽で場合分けする。 除いた元 a かどうかで場合分けします。 Lean：`by_cases hyEq : y = a`\n18. 等しい対象を置き換える。 y が a の場合に置き換えます。 Lean：`subst y`\n19. 得られた証明を現在の結論に適用する。 a は T に属するという仮定があります。 Lean：`exact hx`\n20. 結論を導く定理の前提を新たな目標とする。 a でなければ差集合から T への包含を使います。 Lean：`apply hsub`\n21. 得られた証明を現在の結論に適用する。 X への所属と一点集合への非所属を組み合わせます。 Lean：`exact ⟨hy, fun h => hyEq (Set.mem_singleton_iff.mp h)⟩`"
