import Game.Topics.CardinalityBijections

open Set

World "CardinalityBijections"
Level 29
Title "自然数の例：集合族を帰納法で求める"

Introduction "
後者写像で届かない最初の点と、一往復で増える数を思い出しましょう。`revert n` で段階の番号をゴールに戻すと、帰納法を使えます。
"

/-- 自然数の例：集合族を帰納法で求める。 -/
Statement (n : ℕ) : TextII.sbStage Nat.succ Nat.succ n = ({2 * n} : Set ℕ) := by
  Hint (strict := true) "帰納する変数 {n} をゴールに戻し、「すべての自然数について」という形にします。"
  Hint (hidden := true) (strict := true) "入力例　`revert {n}`"
  revert n
  Hint (strict := true) "基底と帰納段階に分けます。帰納する変数以外の量化はそのまま残します。"
  Hint (hidden := true) (strict := true) "入力例　`apply TextII.natInduction`"
  apply TextII.natInduction
  Hint (strict := true) "最初は添字が 0 の場合です。"
  Hint (hidden := true) (strict := true) "入力例　`exact TextII.succStageZero`"
  exact TextII.succStageZero
  Hint (strict := true) "任意の k で、k の場合から k + 1 の場合を導く補題を渡します。"
  Hint (hidden := true) (strict := true) "入力例　`exact TextII.succStageStep`"
  exact TextII.succStageStep

NewTheorem TextII.succStageStep

Conclusion "
### 紙の証明
第 0 段階は後者写像の像に入らない 0 だけからなる。第 n 段階が {2n} なら後者を二度適用した次の段階は {2n+2} である。よって第 n 段階は常に {2n} である。
"
