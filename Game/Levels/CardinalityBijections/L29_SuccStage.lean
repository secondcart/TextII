import Game.Topics.CardinalityBijections

open Set

World "CardinalityBijections"
Level 29
Title "自然数の例：集合族を帰納法で求める"

Introduction "
第27問の出発点と第28問の一往復の計算を、任意の段階につなげましょう。第17回第16問のように `revert n` で番号をゴールに戻すと帰納法を使えます。
"

/-- 自然数の例：集合族を帰納法で求める。 -/
Statement (n : ℕ) : TextII.sbStage Nat.succ Nat.succ n = ({2 * n} : Set ℕ) := by
  Hint "帰納する変数 {n} をゴールに戻し、「すべての自然数について」という形にします。"
  Hint (hidden := true) "入力例　`revert {n}`"
  revert n
  Hint "第27問の出発点と第28問の一往復を、自然数の帰納法でつなげます。"
  Hint (hidden := true) "入力例　`apply TextII.natInduction`"
  apply TextII.natInduction
  Hint "最初の集合を求めた結果を使いましょう。"
  Hint (hidden := true) "入力例　`exact TextII.succStageZero`"
  exact TextII.succStageZero
  Hint "どの番号でも次の段階を計算できることを、定理として渡します。"
  Hint (hidden := true) "入力例　`exact TextII.succStageStep`"
  exact TextII.succStageStep

NewTheorem TextII.succStageStep

Conclusion "
### 紙の証明
A₀ は 0 だけからなります。Aₙ が 2n だけを含む一点集合なら、後続写像を二度使った Aₙ₊₁ も 2(n + 1) だけを含む一点集合です。したがって帰納法により、どの n でも `Aₙ = {2n}` です。
"
