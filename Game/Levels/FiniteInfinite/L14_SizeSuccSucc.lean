import Game.Doc.CoreObjects
import Game.Topics.FiniteInfinite

World "FiniteInfinite"
Level 14
Title "両方の個数が正の場合"

Introduction "
両側に番号があるとき、第12問の小さな全単射に帰納法の仮定 `ih` を使えるでしょうか。`ih` の相手の個数 k は自由に指定できます。
"

/-- 両方の個数が正の場合。 -/
Statement (m n : ℕ) (ih : ∀ k : ℕ, (Fin m ≃ Fin k) → m = k) (e : Fin (m + 1) ≃ Fin (n + 1)) : m + 1 = n + 1 := by
  Hint (strict := true) "対応する一組の元を除いた全単射を作ります。"
  Hint (hidden := true) (strict := true) "入力例　`have h : {m} = {n} := {ih} {n} (TextII.smallerFinEquiv {m} {n} {e})`"
  have h : m = n := ih n (TextII.smallerFinEquiv m n e)
  Hint "等号の両辺に `Nat.succ` を適用します。"
  Hint (hidden := true) "入力例　`exact congrArg Nat.succ {h}`"
  exact congrArg Nat.succ h

NewDefinition Nat.succ
NewTheorem TextII.finSizeZero

Conclusion "
### 紙の証明
対応する一組を除いて番号を詰めると、`Fin m` と `Fin n` の間の全単射が残ります。帰納法の仮定から `m = n` です。両辺に 1 を足すと、求める等式が得られます。
"
