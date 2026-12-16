import Game.Topics.Connectives

World "Connectives"
Level 13
Title "選言"

Introduction "
P(n) ∨ Q(n) を日本語で読みましょう。仮定は連言です。第3問と同じ考え方を整数の命題に使います。今回は右側を使う方針を練習します。
"

/-- 選言。 -/
Statement (n : ℤ) (h : Even n ∧ 3 ∣ n) : Even n ∨ 3 ∣ n := by
  Hint (strict := true) "偶数性と 3 の倍数であることを、別々に使える形にします。"
  Hint (hidden := true) (strict := true) "入力例　`rcases {h} with ⟨he, h3⟩`"
  rcases h with ⟨he, h3⟩
  Hint (strict := true) "両方そろっているので、今度は右側の「3 の倍数」を選びましょう。"
  Hint (hidden := true) (strict := true) "入力例　`right`"
  right
  Hint (strict := true) "連言から取り出した割り切れるという証明で終わります。"
  Hint (hidden := true) (strict := true) "入力例　`exact {h3}`"
  exact h3

Conclusion "
### 紙の証明
仮定から、n が偶数であることと 3 の倍数であることが同時に分かる。後者が成り立つだけで「偶数または 3 の倍数」と言える。ここでの「または」は両方が成り立つ場合も含む。
"
