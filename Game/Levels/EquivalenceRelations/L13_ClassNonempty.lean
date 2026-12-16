import Game.Topics.EquivalenceRelations

World "EquivalenceRelations"
Level 13
Title "分割の準備：各同値類は空でない"

Introduction "classes R は同値類全体の集合です。S がその元なら、ある a の同値類として表せます。"

/-- 分割の準備：各同値類は空でない。表示された命題を証明してください。 -/
Statement {α : Type*} {R : α → α → Prop} (h : Equivalence R) (S : Set α) (hS : S ∈ TextII.classes R) : ∃ x, x ∈ S := by
  Hint "S が a の同値類であるという等号を取り出します。"
  Hint (hidden := true) "入力例：`rcases hS with ⟨a, heq⟩`。変数名は画面に合わせてください。"
  rcases hS with ⟨a, heq⟩
  Hint "S をその同値類に置き換えます。"
  Hint (hidden := true) "入力例：`subst S`。変数名は画面に合わせてください。"
  subst S
  Hint "a 自身を存在命題の証人として与えます。"
  Hint (hidden := true) "入力例：`exact ⟨a, h.refl a⟩`。変数名は画面に合わせてください。"
  exact ⟨a, h.refl a⟩

NewDefinition TextII.classes

Conclusion "分割の第一条件を証明しました。\n\n### 証明の流れとLeanの対応\n1. 仮定を分解し、必要な証人や条件を取り出す。 S が a の同値類であるという等号を取り出します。 Lean：`rcases hS with ⟨a, heq⟩`\n2. 等しい対象を置き換える。 S をその同値類に置き換えます。 Lean：`subst S`\n3. 得られた証明を現在の結論に適用する。 a 自身を存在命題の証人として与えます。 Lean：`exact ⟨a, h.refl a⟩`"
