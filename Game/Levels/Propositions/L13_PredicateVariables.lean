import Game.Topics.Propositions

World "Propositions"
Level 13
Title "命題関数PとQ"

Introduction "
今度は `P Q : ℝ → Prop` です。P、Q は実数を受け取って命題を返します。P 単独は命題ではありませんが、`P x : Prop` は文脈 x の下の命題です。
前の問題と証明方法は似ています。ただし連言を作るのは P と Q ではなく `P x` と `Q x` です。
"

/-- 命題関数PとQ。表示された命題を証明してください。 -/
Statement (P Q : ℝ → Prop) (x : ℝ) :
    (P x ∧ Q x) → P x := by
  Hint "仮定を置くか、任意の対象を固定する。"
  Hint (hidden := true) "`intro h` で `P x ∧ Q x` の証明を受け取ります。"
  intro h
  Hint "得られた証明を現在の結論に適用する。"
  Hint (hidden := true) "`exact {h}.1` で左側 `P x` の証明を取り出します。"
  exact h.1



Conclusion "
実数 x を固定すれば、P x と Q x は命題なので、連言の左側を取り出せます。
`P : Prop` と `P : ℝ → Prop` は異なる型です。`→` は型の間に置けば関数型を、命題の間に置けば含意を表します。`↔` は二つの命題の論理的同値を表す命題です。
"
