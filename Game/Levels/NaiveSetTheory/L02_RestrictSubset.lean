import Game.Topics.NaiveSetTheory

open Set

World "NaiveSetTheory"
Level 2
Title "限定して作った集合は元の集合の部分集合"

Introduction "限定して作った集合は元の集合の部分集合。仮定と目標の意味を一つずつ確かめましょう。"

/-- 限定して作った集合は元の集合の部分集合。 -/
Statement {α : Type*} (A : Set α) (P : α → Prop) : TextII.restrictSet A P ⊆ A := by
  Hint "部分集合の任意の元 x と所属の証明 hx を取ります。"
  Hint (hidden := true) "入力例：`intro x hx`。変数名は画面に合わせてください。"
  intro x hx
  Hint "所属の定義を連言として展開します。"
  Hint (hidden := true) "入力例：`change x ∈ A ∧ P x at hx`。変数名は画面に合わせてください。"
  change x ∈ A ∧ P x at hx
  Hint "連言の第一成分が元の集合への所属です。"
  Hint (hidden := true) "入力例：`exact hx.1`。変数名は画面に合わせてください。"
  exact hx.1


Conclusion "限定して作った集合は元の集合の部分集合を証明できました。\n\n### 証明の流れとLeanの対応\n1. 仮定を置くか、任意の対象を固定する。 部分集合の任意の元 x と所属の証明 hx を取ります。 Lean：`intro x hx`\n2. 定義上等しい具体的な式に読み替える。 所属の定義を連言として展開します。 Lean：`change x ∈ A ∧ P x at hx`\n3. 得られた証明を現在の結論に適用する。 連言の第一成分が元の集合への所属です。 Lean：`exact hx.1`"
