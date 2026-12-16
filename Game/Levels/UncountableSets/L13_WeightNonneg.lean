import Game.Topics.UncountableSets

open Set
open scoped Topology BigOperators

World "UncountableSets"
Level 13
Title "重みの非負性"

Introduction "重みの非負性。\n\nこの問題の最初の方針：定義を展開する。まず表示ヒントを参考に考え、入力が分からなければ Next hint を開きましょう。"

/-- 重みの非負性。 -/
Statement (n : ℕ) : 0 ≤ TextII.weight n := by
  Hint "重みの定義を展開します。"
  Hint (hidden := true) "入力例：`unfold TextII.weight`。変数名は画面に合わせてください。"
  unfold TextII.weight
  Hint "正の定数とその自然数べきからなる積なので非負です。"
  Hint (hidden := true) "入力例：`positivity`。変数名は画面に合わせてください。"
  positivity

NewTactic «positivity»

Conclusion "証明完了。次の問題でも今回の考え方を利用します。\n\n### 証明の流れとLeanの対応\n1. 定義を展開する。 重みの定義を展開します。 Lean：`unfold TextII.weight`\n2. 現在のゴールに対応する証明操作を行う。 正の定数とその自然数べきからなる積なので非負です。 Lean：`positivity`"
