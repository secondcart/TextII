import Game.Topics.UncountableSets

open Set
open scoped Topology BigOperators

World "UncountableSets"
Level 43
Title "対角線論法を集合の言葉で表す"

Introduction "対角線論法を集合の言葉で表す。仮定とゴールの対応を一つずつ確認しましょう。"

/-- 対角線論法を集合の言葉で表す。 -/
Statement (f : ℕ → TextII.BitSeq) : TextII.bitsToSet (TextII.diagonal f) = {n | n ∉ TextII.bitsToSet (f n)} := by
  Hint "集合の外延性を使います。"
  apply Set.ext
  Hint "任意の添字を取ります。"
  intro n
  Hint "対角成分の反転と集合への非所属を比較する形に展開します。"
  change (!(f n n)) = true ↔ ¬ f n n = true
  Hint "false と true の二つの場合を調べます。"
  cases f n n <;> decide

NewTheorem TextII.diagonalSet

Conclusion "証明完了。次の問題でも今回の考え方を利用します。"
