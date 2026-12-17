import Game.Topics.Connectives

World "Connectives"
Level 15
Title "演習：6の倍数でない整数と連言の否定"

Introduction "
`n` は 6 の倍数でないとします。`n` が偶数である可能性は残っています。3 の倍数である可能性も残っています。では、二つが同時に起こることはあるでしょうか。

ゴールは「少なくとも一方が成り立たない」という選言です。第7問の `TextII.deMorganAnd` を右から左に使って、連言の否定に戻してみましょう。`rw [← 定理名]` で同値を逆向きに使えます。
"

/-- 演習：6の倍数でない整数と連言の否定。 -/
Statement (n : ℤ) (h : ¬ (6 ∣ n)) : ¬ Even n ∨ ¬ (3 ∣ n) := by
  Hint "どちらの条件が成り立たないかを決めずに済むように、二つが同時には成り立たないという形に戻します。"
  Hint (hidden := true) "入力例　`rw [← TextII.deMorganAnd]`"
  rw [← TextII.deMorganAnd]
  Hint "連言を否定するには、偶数であり、かつ 3 の倍数でもあると仮定して矛盾を示します。"
  Hint (hidden := true) "入力例　`intro hboth`"
  intro hboth
  Hint "`{h}` と矛盾させるには、`{n}` が何の倍数だと示せばよいでしょうか。"
  Hint (hidden := true) "入力例　`apply {h}`"
  apply h
  Hint "連言から、偶数であることと 3 の倍数であることを別々に取り出しましょう。"
  Hint (hidden := true) "入力例　`rcases {hboth} with ⟨he, h3⟩`"
  rcases hboth with ⟨he, h3⟩
  Hint "偶数であることを、ある整数を二つ足した数に等しいという形で取り出します。"
  Hint (hidden := true) "入力例　`rcases {he} with ⟨k, hk⟩`"
  rcases he with ⟨k, hk⟩
  Hint "二倍の形に書ける整数が、3 でも割り切れます。整数の等式と整除の条件を一緒に使って 6 で割り切れることを確かめます。"
  Hint (hidden := true) "入力例　`omega`"
  omega

Conclusion "
### 紙の証明
`n` が偶数で、かつ 3 の倍数だと仮定します。2 と 3 は互いに素なので、`n` はその積 6 の倍数です。これは仮定に反します。したがって `n` は偶数でないか、または 3 の倍数ではありません。

`P` を `Even n`、`Q` を `3 ∣ n` とします。`rw [← TextII.deMorganAnd]` の `←` は、ゴールを右辺の `¬ P ∨ ¬ Q` から左辺の `¬ (P ∧ Q)` に書き換える向きです。証明を前提から読むと、`¬ (P ∧ Q)` から `¬ P ∨ ¬ Q` を導いています。これが第7問で排中律を使って示した順方向です。

この向きを使うと、どちらの否定を示すか先に選ばずに済みます。二つの条件を同時に仮定し、偶数の定義から `n = k + k` を取り出すと、`omega` はこの等式と `3 ∣ n` から `6 ∣ n` を示せます。

### 紙で考える課題
`¬ (6 ∣ n)` を仮定しています。書き換え後の `¬ (Even n ∧ 3 ∣ n)` と、もとの結論 `¬ Even n ∨ ¬ (3 ∣ n)` をそれぞれ日本語で読みましょう。どちらの否定が成り立つかを先に決められないのはなぜでしょうか。
"
