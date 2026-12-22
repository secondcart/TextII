import Game.Topics.CountableSets

open Set

World "CountableSets"
Level 13
Title "自然数への番号付けは単射"

Introduction "
第12問を使うには、自然数の番号が等しいという仮定をどの型の等式に移せばよいでしょうか。`(Nat.cast : ℕ → ℤ)` は自然数を整数として読む写像です。
"

/-- 自然数への番号付けは単射。 -/
Statement : Function.Injective TextII.intRank := by
  Hint "自然数としての番号が等しいと仮定します。"
  Hint (hidden := true) "入力例　`intro a b hab`"
  intro a b hab
  Hint (strict := true) "自然数の等式に、整数への型変換を作用させましょう。"
  Hint (hidden := true) (strict := true) "入力例　`have h := congrArg (Nat.cast : ℕ → ℤ) {hab}`"
  have h := congrArg (Nat.cast : ℕ → ℤ) hab
  Hint "整数の番号付けの等号に戻します。"
  Hint (hidden := true) "入力例　`rw [TextII.intRankCast {a}, TextII.intRankCast {b}] at {h}`"
  rw [TextII.intRankCast a, TextII.intRankCast b] at h
  Hint "整数の番号付けの単射性を適用します。"
  Hint (hidden := true) "入力例　`exact TextII.intRankZInj {h}`"
  exact TextII.intRankZInj h

NewDefinition Nat.cast
NewTheorem TextII.intRankZInj

Conclusion "
### 証明を振り返る
両辺に同じ型変換を施し、第11問で整数の番号どうしの等式に戻します。第12問の単射性から入力が等しくなり、型変換の後も重複がないと分かります。
"
