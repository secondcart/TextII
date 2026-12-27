import Game.Topics.ChoiceAxiom

open Set

World "ChoiceAxiom"
Level 12
Title "有限選択を帰納法で証明する"

Introduction "
第9問の出発点と第11問の帰納段階を結ぶには、集合の個数と集合族のどちらを先に量化しておけばよいでしょうか。
"

/-- 有限選択を帰納法で証明する。 -/
Statement {α : Type*} (n : ℕ) : ∀ A : Fin n → Set α, (∀ i, (A i).Nonempty) → ∃ c : Fin n → α, TextII.IsChoiceFunction A c := by
  Hint "`{n}` をゴールに戻し、個数についての全称命題にしましょう。"
  Hint (hidden := true) "入力例　`revert {n}`"
  revert n
  Hint "族の量化を残したまま、自然数についての帰納法を適用します。"
  Hint (hidden := true) "入力例　`apply TextII.natInduction`"
  apply TextII.natInduction
  Hint "添字が 0 個のときに必要な定理を第9問から探します。"
  Hint (hidden := true) "入力例　`exact TextII.finiteChoiceZero`"
  exact TextII.finiteChoiceZero
  Hint "一つ増やすときの関数の作り方は、第11問で証明しました。"
  Hint (hidden := true) "入力例　`exact TextII.finiteChoiceStep`"
  exact TextII.finiteChoiceStep

NewTheorem TextII.finiteChoice
DisabledTheorem TextII.finiteChoice

Conclusion "
### 紙の証明
集合が 0 個なら空の関数が使えます。`n` 個で選べると仮定し、`n + 1` 個の族を取ります。先頭の非空性から元を一つ取り、残りの `n` 個では帰納法の仮定を使います。二つをつなげばどの添字でも条件が成立します。こうして、どの有限個についても選択公理を使わずに選択関数の存在が示せました。

### 紙で考える課題
自然数を添字とする非空集合の族を考えます。最初の `n` 個について選べることがすべての `n` で分かれば、それだけで全体の選択関数が得られますか。長さの異なる二つの選び方が、共通部分で食い違う例を考えてください。
"
