import Game.Topics.UncountableSets

open Set
open scoped Topology BigOperators

World "UncountableSets"
Level 13
Title "重みの非負性"

Introduction "重みの非負性。仮定とゴールの対応を一つずつ確認しましょう。"

/-- 重みの非負性。 -/
Statement (n : ℕ) : 0 ≤ TextII.weight n := by
  Hint "重みの定義を展開します。"
  unfold TextII.weight
  Hint "正の定数とその自然数べきからなる積なので非負です。"
  positivity

NewTactic «positivity»

Conclusion "証明完了。次の問題でも今回の考え方を利用します。"
