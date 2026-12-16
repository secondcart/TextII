import Game.Topics.UncountableSets

open Set
open scoped Topology BigOperators

World "UncountableSets"
Level 39
Title "1の位置を部分集合にする"

Introduction "1の位置を部分集合にする。\n\nこの問題の最初の方針：両辺が定義上等しいことを確認する。まず表示ヒントを参考に考え、入力が分からなければ Next hint を開きましょう。"

/-- 1の位置を部分集合にする。 -/
Statement (s : TextII.BitSeq) (n : ℕ) : n ∈ TextII.bitsToSet s ↔ s n = true := by
  Hint "bitsToSet の定義を読むだけで同値が成立します。"
  Hint (hidden := true) "入力例：`rfl`。変数名は画面に合わせてください。"
  rfl

NewDefinition TextII.bitsToSet

Conclusion "証明完了。次の問題でも今回の考え方を利用します。\n\n### 証明の流れとLeanの対応\n1. 両辺が定義上等しいことを確認する。 bitsToSet の定義を読むだけで同値が成立します。 Lean：`rfl`"
