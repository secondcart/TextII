import Game.Topics.PowersetsProducts

World "PowersetsProducts"
Level 3
Title "集合自身は冪集合の元"

Introduction "A 自身も A の部分集合です。包含の定義に戻って証明します。"

/-- 集合自身は冪集合の元。表示された命題を証明してください。 -/
Statement {α : Type*} (A : Set α) : A ∈ Set.powerset A := by
  Hint "定義上等しい具体的な式に読み替える。"
  Hint (hidden := true) "冪集合への所属を `change A ⊆ A` で展開します。"
  change A ⊆ A
  Hint "任意の x が A に属すると仮定します。"
  Hint (hidden := true) "入力例：`intro x hx`。変数名は画面に合わせてください。"
  intro x hx
  Hint "ゴールは仮定 hx と一致します。"
  Hint (hidden := true) "入力例：`exact hx`。変数名は画面に合わせてください。"
  exact hx

Conclusion "空集合と A 自身は常に冪集合の元ですが、A が空なら同じ元です。\n\n### 証明の流れとLeanの対応\n1. 定義上等しい具体的な式に読み替える。 Lean：`change A ⊆ A`\n2. 仮定を置くか、任意の対象を固定する。 任意の x が A に属すると仮定します。 Lean：`intro x hx`\n3. 得られた証明を現在の結論に適用する。 ゴールは仮定 hx と一致します。 Lean：`exact hx`"
