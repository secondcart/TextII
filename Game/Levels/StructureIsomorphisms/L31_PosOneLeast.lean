import Game.Topics.StructureIsomorphisms

open Set

World "StructureIsomorphisms"
Level 31
Title "正の自然数の最小元は1"

Introduction "正の自然数の最小元は1。定義と既習の定理を一つずつ使いましょう。"

/-- 正の自然数の最小元は1。 -/
Statement (n : TextII.PosNat) : TextII.posOne ≤ n := by
  Hint "部分型に含まれる正値性を取り出します。"
  have hn := n.property
  Hint "正の自然数の順序を通常の自然数の順序に直します。"
  change 1 ≤ n.val
  Hint "0より大きい自然数は1以上です。"
  omega

NewTheorem TextII.noMultiplicativeBijection

Conclusion "この問題をクリアしました。次の問題へ進みましょう。"
