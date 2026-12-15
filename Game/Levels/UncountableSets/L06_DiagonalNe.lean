import Game.Topics.UncountableSets

open Set
open scoped Topology BigOperators

World "UncountableSets"
Level 6
Title "対角線で作った列は各列と異なる"

Introduction "対角線で作った列は各列と異なる。仮定とゴールの対応を一つずつ確認しましょう。"

/-- 対角線で作った列は各列と異なる。 -/
Statement (f : ℕ → TextII.BitSeq) (n : ℕ) : TextII.diagonal f ≠ f n := by
  Hint "二つの列が等しいと仮定し、矛盾を導きます。"
  intro h
  Hint "列を第n成分に送る写像を等号の両辺に適用します。"
  have hn : TextII.diagonal f n = f n n := congrArg (fun s : TextII.BitSeq => s n) h
  Hint "演習20.3の成分の不一致と矛盾します。"
  exact TextII.exercise20_3 f n hn

NewTheorem TextII.exercise20_3

Conclusion "証明完了。次の問題でも今回の考え方を利用します。"
