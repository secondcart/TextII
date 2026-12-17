import Game.Topics.Connectives

World "Connectives"
Level 13
Title "演習：偶数または3の倍数"

Introduction "
第12問と同じく、`P(n)` は「`n` は偶数である」、`Q(n)` は「`n` は 3 の倍数である」を表します。`P(n) ∨ Q(n)` を日本語で読みましょう。

仮定は連言で、ゴールは選言です。第3問では左側を使いました。今回は右側を使ってみましょう。
"

/-- 演習：偶数または3の倍数。 -/
Statement (n : ℤ) (h : Even n ∧ 3 ∣ n) : Even n ∨ 3 ∣ n := by
  Hint "偶数性と 3 の倍数であることを、別々に使える形にします。"
  Hint (hidden := true) "入力例　`rcases {h} with ⟨he, h3⟩`"
  rcases h with ⟨he, h3⟩
  Hint "両方そろっているので、今度は右側の「3 の倍数」を選びましょう。"
  Hint (hidden := true) "入力例　`right`"
  right
  Hint "連言から取り出した割り切れるという証明で終わります。"
  Hint (hidden := true) "入力例　`exact {h3}`"
  exact h3

Conclusion "
### 紙の証明
`n` は偶数で、かつ 3 の倍数だと仮定しました。このうち 3 の倍数であることだけでも、選言の右側が成り立ちます。今回は左側も成り立つので、左を選んでも証明できます。

### 紙で考える課題
`P(n) ∨ Q(n)`、すなわち `Even n ∨ 3 ∣ n` を日本語で読みましょう。左だけ、右だけ、両方が成り立つ整数を一つずつ挙げましょう。
"
