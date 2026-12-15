import Game.Topics.UncountableSets

open Set
open scoped Topology BigOperators

World "UncountableSets"
Level 7
Title "どの列挙も全射ではない"

Introduction "どの列挙も全射ではない。仮定とゴールの対応を一つずつ確認しましょう。"

/-- どの列挙も全射ではない。 -/
Statement (f : ℕ → TextII.BitSeq) : ¬ Function.Surjective f := by
  Hint "全射性を仮定します。"
  intro hf
  Hint "対角線で作った列にも原像があるはずです。"
  rcases hf (TextII.diagonal f) with ⟨n, hn⟩
  Hint "列全体の不一致に、向きを逆にした等号を適用します。"
  exact TextII.diagonalNe f n hn.symm

NewTheorem TextII.diagonalNe

Conclusion "証明完了。次の問題でも今回の考え方を利用します。"
