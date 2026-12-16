import Game.Topics.ChoiceAxiom

open Set

World "ChoiceAxiom"
Level 12
Title "有限個の選択関数の存在：数学的帰納法"

Introduction "
集合の個数に関する帰納法です。すべての集合族を量化したまま、`TextII.natInduction` を使います。
"

/-- 有限個の選択関数の存在：数学的帰納法。 -/
Statement {α : Type*} (n : ℕ) : ∀ A : Fin n → Set α, (∀ i, (A i).Nonempty) → ∃ c : Fin n → α, TextII.IsChoiceFunction A c := by
  Hint (strict := true) "帰納する変数 {n} をゴールに戻し、「すべての自然数について」という形にします。"
  Hint (hidden := true) (strict := true) "入力例　`revert {n}`"
  revert n
  Hint (strict := true) "基底と帰納段階に分けます。帰納する変数以外の量化はそのまま残します。"
  Hint (hidden := true) (strict := true) "入力例　`apply TextII.natInduction`"
  apply TextII.natInduction
  Hint (strict := true) "最初は添字が 0 の場合です。"
  Hint (hidden := true) (strict := true) "入力例　`exact TextII.finiteChoiceZero`"
  exact TextII.finiteChoiceZero
  Hint (strict := true) "任意の k で、k の場合から k + 1 の場合を導く補題を渡します。"
  Hint (hidden := true) (strict := true) "入力例　`exact TextII.finiteChoiceStep`"
  exact TextII.finiteChoiceStep

NewTheorem TextII.finiteChoiceStep

Conclusion "
### 紙の証明
集合が一つもなければ空の関数が条件を満たす。集合が一つ増えたら、その先頭の集合から元を一つ取り、残りには帰納法の仮定を使う。この二つをつなげばすべての集合から選べる。
"
