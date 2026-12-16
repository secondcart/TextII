import Game.Topics.ChoiceAxiom

open Set

World "ChoiceAxiom"
Level 23
Title "三元集合の真部分集合に空集合が含まれる"

Introduction "三元集合の真部分集合に空集合が含まれる。仮定と証明目標を確認しましょう。"

/-- 三元集合の真部分集合に空集合が含まれる。 -/
Statement : (∅ : Set (Fin 3)) ∈ TextII.properThree := by
  Hint "真部分集合の条件を展開します。"
  Hint (hidden := true) "入力例：`change (∅ : Set (Fin 3)) ≠ Set.univ`。変数名は画面に合わせてください。"
  change (∅ : Set (Fin 3)) ≠ Set.univ
  Hint "空集合が全体集合と等しいと仮定します。"
  Hint (hidden := true) "入力例：`intro h`。変数名は画面に合わせてください。"
  intro h
  Hint (strict := true) "全体集合は0を含みます。"
  Hint (hidden := true) "入力例：`have hx : (0 : Fin 3) ∈ (Set.univ : Set (Fin 3)) := Set.mem_univ 0`。変数名は画面に合わせてください。"
  have hx : (0 : Fin 3) ∈ (Set.univ : Set (Fin 3)) := Set.mem_univ 0
  Hint "等号で空集合への所属に書き換えます。"
  Hint (hidden := true) "入力例：`rw [← h] at hx`。変数名は画面に合わせてください。"
  rw [← h] at hx
  Hint "空集合への所属は矛盾です。"
  Hint (hidden := true) "入力例：`exact hx`。変数名は画面に合わせてください。"
  exact hx

NewDefinition TextII.properThree
NewTheorem TextII.unitIntervalNotWellOrdered

Conclusion "三元集合の真部分集合に空集合が含まれるを証明できました。\n\n### 証明の流れとLeanの対応\n1. 定義上等しい具体的な式に読み替える。 真部分集合の条件を展開します。 Lean：`change (∅ : Set (Fin 3)) ≠ Set.univ`\n2. 仮定を置くか、任意の対象を固定する。 空集合が全体集合と等しいと仮定します。 Lean：`intro h`\n3. 後で利用する中間結果を証明する。 全体集合は0を含みます。 Lean：`have hx : (0 : Fin 3) ∈ (Set.univ : Set (Fin 3)) := Set.mem_univ 0`\n4. 等式または同値を用いて書き換える。 等号で空集合への所属に書き換えます。 Lean：`rw [← h] at hx`\n5. 得られた証明を現在の結論に適用する。 空集合への所属は矛盾です。 Lean：`exact hx`"
