import Game.Topics.EquivalenceRelations

World "EquivalenceRelations"
Level 28
Title "演習11.8-B準備：剰余は四通り"

Introduction "整数の剰余は正の除数4に対して0以上4未満なので、四つの整数のどれかです。"

/-- 演習11.8-B準備：剰余は四通り。表示された命題を証明してください。 -/
Statement (n : ℤ) : n % 4 = 0 ∨ n % 4 = 1 ∨ n % 4 = 2 ∨ n % 4 = 3 := by
  Hint "定数4による整数の剰余について四通りの可能性を確認します。"
  Hint (hidden := true) "入力例：`omega`。変数名は画面に合わせてください。"
  omega


Conclusion "同値類の列挙には候補が尽くされていることが必要です。\n\n### 証明の流れとLeanの対応\n1. 整数・自然数の線形算術を確認する。 定数4による整数の剰余について四通りの可能性を確認します。 Lean：`omega`"
