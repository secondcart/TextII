import Game.Topics.UncountableSets

open Set
open scoped Topology BigOperators

World "UncountableSets"
Level 19
Title "尾部の第n成分"

Introduction "尾部の第n成分。\n\nこの問題の最初の方針：両辺が定義上等しいことを確認する。まず表示ヒントを参考に考え、入力が分からなければ Next hint を開きましょう。"

/-- 尾部の第n成分。 -/
Statement (s : TextII.BitSeq) (n : ℕ) : TextII.tailSeq s n = s (n + 1) := by
  Hint "先頭を一つ除いた列の定義そのものです。"
  Hint (hidden := true) "入力例：`rfl`。変数名は画面に合わせてください。"
  rfl

NewDefinition TextII.tailSeq

Conclusion "証明完了。次の問題でも今回の考え方を利用します。\n\n### 証明の流れとLeanの対応\n1. 両辺が定義上等しいことを確認する。 先頭を一つ除いた列の定義そのものです。 Lean：`rfl`"
