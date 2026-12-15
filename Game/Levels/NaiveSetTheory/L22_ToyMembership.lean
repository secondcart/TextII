import Game.Topics.NaiveSetTheory

open Set

World "NaiveSetTheory"
Level 22
Title "具体例：空集合は空集合だけを含む集合に属する"

Introduction "false を空集合、true を空集合だけを含む集合に見立てます。これは二対象の関係の例であり、ZFC のモデルではありません。"

/-- 具体例：空集合は空集合だけを含む集合に属する。 -/
Statement : TextII.toyMem false true := by
  Hint "toyMem の定義を展開します。"
  change false = false ∧ true = true
  Hint "二つの等号はそれぞれ反射律です。"
  exact ⟨rfl, rfl⟩

NewDefinition TextII.toyMem

Conclusion "具体例：空集合は空集合だけを含む集合に属するを証明できました。"
