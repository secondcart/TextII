import Game.Topics.ChoiceAxiom

open Set

World "ChoiceAxiom"
Level 16
Title "演習24.3(1)-A：隣接する自然数から小さい方を選ぶ"

Introduction "A_n は n と n+1 からなる集合です。明示的に n を選ぶので一般の選択原理は不要です。"

/-- 演習24.3(1)-A：隣接する自然数から小さい方を選ぶ。 -/
Statement : TextII.IsChoiceFunction TextII.adjacentFamily (fun n => n) := by
  Hint "任意の自然数 n を取ります。"
  Hint (hidden := true) "入力例：`intro n`。変数名は画面に合わせてください。"
  intro n
  Hint "選択条件を具体的な集合への所属に変換します。"
  Hint (hidden := true) "入力例：`change n ∈ (\\{n, n + 1} : Set ℕ)`。変数名は画面に合わせてください。"
  change n ∈ ({n, n + 1} : Set ℕ)
  Hint "n は最初に挿入した元です。"
  Hint (hidden := true) "入力例：`exact Set.mem_insert_iff.mpr (Or.inl rfl)`。変数名は画面に合わせてください。"
  exact Set.mem_insert_iff.mpr (Or.inl rfl)

NewDefinition TextII.adjacentFamily
NewTheorem TextII.countableChoice

Conclusion "演習24.3(1)-A：隣接する自然数から小さい方を選ぶを証明できました。\n\n### 証明の流れとLeanの対応\n1. 仮定を置くか、任意の対象を固定する。 任意の自然数 n を取ります。 Lean：`intro n`\n2. 定義上等しい具体的な式に読み替える。 選択条件を具体的な集合への所属に変換します。 Lean：`change n ∈ ({n, n + 1} : Set ℕ)`\n3. 得られた証明を現在の結論に適用する。 n は最初に挿入した元です。 Lean：`exact Set.mem_insert_iff.mpr (Or.inl rfl)`"
