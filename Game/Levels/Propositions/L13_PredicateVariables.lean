import Game.Topics.Propositions

World "Propositions"
Level 13
Title "命題関数PとQ"

Introduction "
今度は `P Q : ℝ → Prop` です。P、Q は実数を受け取って命題を返します。P 単独は命題ではありませんが、`P x : Prop` は文脈 x の下の命題です。
前の問題と証明方法は似ています。ただし連言を作るのは P と Q ではなく `P x` と `Q x` です。
"

/-- 命題関数PとQ。 -/
Statement (P Q : ℝ → Prop) (x : ℝ) :
    (P x ∧ Q x) → P x := by
  Hint (strict := true) "x を固定すると P x と Q x はそれぞれ命題です。両方が成り立つという仮定を受け取ります。"
  Hint (hidden := true) (strict := true) "入力例　`intro h`"
  intro h
  Hint (strict := true) "必要なのはこの x についての P x です。連言の第一成分にあります。"
  Hint (hidden := true) (strict := true) "入力例　`exact {h}.1`"
  exact h.1

Conclusion "
### 紙の証明
実数 x を固定すれば、P x と Q x は命題なので、連言の左側を取り出せます。
`P : Prop` と `P : ℝ → Prop` は異なる型です。`→` は型の間に置けば関数型を、命題の間に置けば含意を表します。`↔` は二つの命題の論理的同値を表す命題です。
"
