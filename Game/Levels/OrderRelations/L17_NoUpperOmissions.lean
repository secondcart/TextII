import Game.Topics.OrderRelations

World "OrderRelations"
Level 17
Title "台集合を制限すると上界が存在しない"

Introduction "X の真部分集合を台集合とします。異なる二元を除いた二集合をともに含む真部分集合はありません。"

/-- 台集合を制限すると上界が存在しない。表示された命題を証明してください。 -/
Statement {α : Type*} (X : Set α) (a b : α) (hne : a ≠ b) : ¬ ∃ T ∈ TextII.properSets X, X \ {a} ⊆ T ∧ X \ {b} ⊆ T := by
  Hint "任意の二元の等号で場合分けできるようにします。"
  Hint (hidden := true) "入力例：`classical`。変数名は画面に合わせてください。"
  classical
  Hint "真部分集合の中に共通の上界 T があると仮定します。"
  Hint (hidden := true) "入力例：`intro h`。変数名は画面に合わせてください。"
  intro h
  Hint "上界候補と二つの包含を取り出します。"
  Hint (hidden := true) "入力例：`rcases h with ⟨T, hT, haT, hbT⟩`。変数名は画面に合わせてください。"
  rcases h with ⟨T, hT, haT, hbT⟩
  Hint "真部分集合性を展開します。"
  Hint (hidden := true) "入力例：`change T ⊆ X ∧ T ≠ X at hT`。変数名は画面に合わせてください。"
  change T ⊆ X ∧ T ≠ X at hT
  Hint "T = X を示せば矛盾です。"
  Hint (hidden := true) "入力例：`apply hT.2`。変数名は画面に合わせてください。"
  apply hT.2
  Hint "X が T に含まれることを示します。"
  Hint (hidden := true) "入力例：`apply Set.Subset.antisymm hT.1`。変数名は画面に合わせてください。"
  apply Set.Subset.antisymm hT.1
  Hint "X の任意の元 x を取ります。"
  Hint (hidden := true) "入力例：`intro x hx`。変数名は画面に合わせてください。"
  intro x hx
  Hint (strict := true) "x が a かどうかで分けます。"
  Hint (hidden := true) "入力例：`by_cases hxa : x = a`。変数名は画面に合わせてください。"
  by_cases hxa : x = a
  Hint "x を a に置き換えます。"
  Hint (hidden := true) "入力例：`subst x`。変数名は画面に合わせてください。"
  subst x
  Hint "a は b を除いた集合に属します。"
  Hint (hidden := true) "入力例：`apply hbT`。変数名は画面に合わせてください。"
  apply hbT
  Hint "a と b は異なります。"
  Hint (hidden := true) "入力例：`exact ⟨hx, fun h => hne (Set.mem_singleton_iff.mp h)⟩`。変数名は画面に合わせてください。"
  exact ⟨hx, fun h => hne (Set.mem_singleton_iff.mp h)⟩
  Hint "x が a でないなら a を除いた集合を使います。"
  Hint (hidden := true) "入力例：`apply haT`。変数名は画面に合わせてください。"
  apply haT
  Hint "差集合への所属を与えます。"
  Hint (hidden := true) "入力例：`exact ⟨hx, fun h => hxa (Set.mem_singleton_iff.mp h)⟩`。変数名は画面に合わせてください。"
  exact ⟨hx, fun h => hxa (Set.mem_singleton_iff.mp h)⟩


Conclusion "上界や上限は台集合に依存します。\n\n### 証明の流れとLeanの対応\n1. 古典論理の決定可能性を利用できるようにする。 任意の二元の等号で場合分けできるようにします。 Lean：`classical`\n2. 仮定を置くか、任意の対象を固定する。 真部分集合の中に共通の上界 T があると仮定します。 Lean：`intro h`\n3. 仮定を分解し、必要な証人や条件を取り出す。 上界候補と二つの包含を取り出します。 Lean：`rcases h with ⟨T, hT, haT, hbT⟩`\n4. 定義上等しい具体的な式に読み替える。 真部分集合性を展開します。 Lean：`change T ⊆ X ∧ T ≠ X at hT`\n5. 結論を導く定理の前提を新たな目標とする。 T = X を示せば矛盾です。 Lean：`apply hT.2`\n6. 結論を導く定理の前提を新たな目標とする。 X が T に含まれることを示します。 Lean：`apply Set.Subset.antisymm hT.1`\n7. 仮定を置くか、任意の対象を固定する。 X の任意の元 x を取ります。 Lean：`intro x hx`\n8. 命題の真偽で場合分けする。 x が a かどうかで分けます。 Lean：`by_cases hxa : x = a`\n9. 等しい対象を置き換える。 x を a に置き換えます。 Lean：`subst x`\n10. 結論を導く定理の前提を新たな目標とする。 a は b を除いた集合に属します。 Lean：`apply hbT`\n11. 得られた証明を現在の結論に適用する。 a と b は異なります。 Lean：`exact ⟨hx, fun h => hne (Set.mem_singleton_iff.mp h)⟩`\n12. 結論を導く定理の前提を新たな目標とする。 x が a でないなら a を除いた集合を使います。 Lean：`apply haT`\n13. 得られた証明を現在の結論に適用する。 差集合への所属を与えます。 Lean：`exact ⟨hx, fun h => hxa (Set.mem_singleton_iff.mp h)⟩`"
