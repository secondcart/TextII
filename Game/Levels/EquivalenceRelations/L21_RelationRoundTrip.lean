import Game.Topics.EquivalenceRelations

World "EquivalenceRelations"
Level 21
Title "定理11.6：同値関係を一往復して復元する"

Introduction "同値関係から同値類全体を作り、同じ同値類に属する関係を作ります。元の関係と同値であることを証明します。"

/-- 定理11.6：同値関係を一往復して復元する。表示された命題を証明してください。 -/
Statement {α : Type*} {R : α → α → Prop} (h : Equivalence R) (a b : α) : TextII.sameBlock (TextII.classes R) a b ↔ R a b := by
  Hint "双方向を示します。"
  Hint (hidden := true) "入力例：`constructor`。変数名は画面に合わせてください。"
  constructor
  Hint "a,b が同じ同値類に属すると仮定します。"
  Hint (hidden := true) "入力例：`intro hab`。変数名は画面に合わせてください。"
  intro hab
  Hint "共通のブロックを取り出します。"
  Hint (hidden := true) "入力例：`rcases hab with ⟨S, hS, ha, hb⟩`。変数名は画面に合わせてください。"
  rcases hab with ⟨S, hS, ha, hb⟩
  Hint "S が c の同値類であることを取り出します。"
  Hint (hidden := true) "入力例：`rcases hS with ⟨c, heq⟩`。変数名は画面に合わせてください。"
  rcases hS with ⟨c, heq⟩
  Hint "S を c の同値類に置き換えます。"
  Hint (hidden := true) "入力例：`subst S`。変数名は画面に合わせてください。"
  subst S
  Hint "a の所属を関係に変えます。"
  Hint (hidden := true) "入力例：`change R a c at ha`。変数名は画面に合わせてください。"
  change R a c at ha
  Hint "b の所属を関係に変えます。"
  Hint (hidden := true) "入力例：`change R b c at hb`。変数名は画面に合わせてください。"
  change R b c at hb
  Hint "a から c、c から b をつなぎます。"
  Hint (hidden := true) "入力例：`exact h.trans ha (h.symm hb)`。変数名は画面に合わせてください。"
  exact h.trans ha (h.symm hb)
  Hint "逆向きでは R a b を仮定します。"
  Hint (hidden := true) "入力例：`intro hab`。変数名は画面に合わせてください。"
  intro hab
  Hint "b の同値類を共通のブロックとして選びます。"
  Hint (hidden := true) "入力例：`exact ⟨TextII.eqClass R b, ⟨b, rfl⟩, hab, h.refl b⟩`。変数名は画面に合わせてください。"
  exact ⟨TextII.eqClass R b, ⟨b, rfl⟩, hab, h.refl b⟩


NewTheorem TextII.partitionEquiv

Conclusion "各 a,b について元の関係を復元できました。\n\n### 証明の流れとLeanの対応\n1. 結論を構成する条件を個別に示す。 双方向を示します。 Lean：`constructor`\n2. 仮定を置くか、任意の対象を固定する。 a,b が同じ同値類に属すると仮定します。 Lean：`intro hab`\n3. 仮定を分解し、必要な証人や条件を取り出す。 共通のブロックを取り出します。 Lean：`rcases hab with ⟨S, hS, ha, hb⟩`\n4. 仮定を分解し、必要な証人や条件を取り出す。 S が c の同値類であることを取り出します。 Lean：`rcases hS with ⟨c, heq⟩`\n5. 等しい対象を置き換える。 S を c の同値類に置き換えます。 Lean：`subst S`\n6. 定義上等しい具体的な式に読み替える。 a の所属を関係に変えます。 Lean：`change R a c at ha`\n7. 定義上等しい具体的な式に読み替える。 b の所属を関係に変えます。 Lean：`change R b c at hb`\n8. 得られた証明を現在の結論に適用する。 a から c、c から b をつなぎます。 Lean：`exact h.trans ha (h.symm hb)`\n9. 仮定を置くか、任意の対象を固定する。 逆向きでは R a b を仮定します。 Lean：`intro hab`\n10. 得られた証明を現在の結論に適用する。 b の同値類を共通のブロックとして選びます。 Lean：`exact ⟨TextII.eqClass R b, ⟨b, rfl⟩, hab, h.refl b⟩`"
