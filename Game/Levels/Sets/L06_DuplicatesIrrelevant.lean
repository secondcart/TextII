import Game.Topics.Sets

World "Sets"
Level 6
Title "外延性：重複しても同じ集合"

Introduction "
同じ要素が複数回記述されても集合は変わりません。前問で学んだ外延性と、同じ命題を二度選言しても意味が変わらないことを使います。
"

/-- 外延性：重複しても同じ集合。表示された命題を証明してください。 -/
Statement : ({1, 1, 2, 3} : Set ℤ) = {1, 2, 3} := by
  Hint "対象の等しさを成分ごとの条件に帰着する。"
  Hint (hidden := true) "`ext x` で任意の元の所属条件を比較します。"
  ext x
  Hint "定義上等しい具体的な式に読み替える。"
  Hint (hidden := true) "`change ({x} = 1 ∨ {x} = 1 ∨ {x} = 2 ∨ {x} = 3) ↔ ({x} = 1 ∨ {x} = 2 ∨ {x} = 3)` と展開します。"
  change (x = 1 ∨ x = 1 ∨ x = 2 ∨ x = 3) ↔ (x = 1 ∨ x = 2 ∨ x = 3)
  Hint "指定された規則で式を簡約する。"
  Hint (hidden := true) "`simp only [← or_assoc, or_self]` で重複した選言を取り除きます。"
  simp only [← or_assoc, or_self]

NewTheorem or_assoc or_self

Conclusion "
集合における重複は、所属条件の選言の重複に対応します。
"
