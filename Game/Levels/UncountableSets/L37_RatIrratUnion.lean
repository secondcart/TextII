import Game.Topics.UncountableSets

open Set
open scoped Topology BigOperators

World "UncountableSets"
Level 37
Title "演習20.4-A：有理数と無理数の和は全実数"

Introduction "演習20.4-A：有理数と無理数の和は全実数。\n\nこの問題の最初の方針：結論を導く定理の前提を新たな目標とする。まず表示ヒントを参考に考え、入力が分からなければ Next hint を開きましょう。"

/-- 演習20.4-A：有理数と無理数の和は全実数。 -/
Statement : TextII.rationalReals ∪ TextII.irrationalReals = Set.univ := by
  Hint "集合の等号を任意の元の所属の同値に帰着します。"
  Hint (hidden := true) "入力例：`apply Set.ext`。変数名は画面に合わせてください。"
  apply Set.ext
  Hint "任意の実数を取ります。"
  Hint (hidden := true) "入力例：`intro x`。変数名は画面に合わせてください。"
  intro x
  Hint "和集合と差集合の所属条件を展開します。"
  Hint (hidden := true) "入力例：`change (x ∈ TextII.rationalReals ∨ (True ∧ x ∉ TextII.rationalReals)) ↔ True`。変数名は画面に合わせてください。"
  change (x ∈ TextII.rationalReals ∨ (True ∧ x ∉ TextII.rationalReals)) ↔ True
  Hint (strict := true) "排中律により有理数に属するかどうかを場合分けします。"
  Hint (hidden := true) "入力例：`by_cases h : x ∈ TextII.rationalReals`。変数名は画面に合わせてください。"
  by_cases h : x ∈ TextII.rationalReals
  Hint "属する場合は左の選言が真です。"
  Hint (hidden := true) "入力例：`simp [h]`。変数名は画面に合わせてください。"
  simp [h]
  Hint "属さない場合は右の選言が真です。"
  Hint (hidden := true) "入力例：`simp [h]`。変数名は画面に合わせてください。"
  simp [h]

NewDefinition TextII.irrationalReals

Conclusion "証明完了。次の問題でも今回の考え方を利用します。\n\n### 証明の流れとLeanの対応\n1. 結論を導く定理の前提を新たな目標とする。 集合の等号を任意の元の所属の同値に帰着します。 Lean：`apply Set.ext`\n2. 仮定を置くか、任意の対象を固定する。 任意の実数を取ります。 Lean：`intro x`\n3. 定義上等しい具体的な式に読み替える。 和集合と差集合の所属条件を展開します。 Lean：`change (x ∈ TextII.rationalReals ∨ (True ∧ x ∉ TextII.rationalReals)) ↔ True`\n4. 命題の真偽で場合分けする。 排中律により有理数に属するかどうかを場合分けします。 Lean：`by_cases h : x ∈ TextII.rationalReals`\n5. 指定された規則で式を簡約する。 属する場合は左の選言が真です。 Lean：`simp [h]`\n6. 指定された規則で式を簡約する。 属さない場合は右の選言が真です。 Lean：`simp [h]`"
