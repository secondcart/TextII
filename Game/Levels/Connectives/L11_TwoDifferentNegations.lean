import Game.Topics.Connectives

World "Connectives"
Level 11
Title "反例：連言の否定から二つの否定が従うか"

Introduction "
`P` を「`n` は偶数である」、`Q` を「`n` は 3 の倍数である」とします。次の二つを読み比べましょう。

- `¬ (P ∧ Q)` は「`n` が偶数かつ 3 の倍数である」という主張全体を否定します。
- `¬ P ∧ ¬ Q` は「`n` は偶数でも 3 の倍数でもない」と、二つの条件をそれぞれ否定します。

前者から後者がいつでも従う、という推論を反例で否定します。第1回第4問と同じように、前提が真で結論が偽になる整数を一つ探しましょう。
"

/-- 反例：連言の否定から二つの否定が従うか。 -/
Statement : ¬ (∀ n : ℤ, ¬ (Even n ∧ 3 ∣ n) → (¬ Even n ∧ ¬ (3 ∣ n))) := by
  Hint "第1回第4問と同じく、この推論がすべての整数で成り立つと仮定して矛盾を目指します。"
  Hint (hidden := true) "入力例　`intro h`"
  intro h
  Hint (strict := true) "二つの条件の片方だけが成り立つ整数を探します。偶数のうち、3 で割り切れないものはありますか。まず割り切れないことを確かめましょう。"
  Hint (hidden := true) (strict := true) "入力例　`have h3 : ¬ (3 ∣ (2 : ℤ)) := by norm_num`"
  have h3 : ¬ (3 ∣ (2 : ℤ)) := by norm_num
  Hint (strict := true) "連言の右側が成り立たないことは `{h3}` で分かります。これを使って、連言全体の否定を証明します。"
  Hint (hidden := true) (strict := true) "入力例　`have hNotBoth : ¬ (Even (2 : ℤ) ∧ 3 ∣ (2 : ℤ)) := by simp [{h3}]`"
  have hNotBoth : ¬ (Even (2 : ℤ) ∧ 3 ∣ (2 : ℤ)) := by simp [h3]
  Hint (strict := true) "仮定 `{h}` に、選んだ整数と今の前提の証明 `{hNotBoth}` を渡すと、どんな結論になりますか。"
  Hint (hidden := true) (strict := true) "入力例　`have hbad := {h} 2 {hNotBoth}`"
  have hbad := h 2 hNotBoth
  Hint "結論の左側は、選んだ数が偶数であることを否定しています。これと矛盾させるため、偶数性をゴールにしましょう。"
  Hint (hidden := true) "入力例　`apply {hbad}.1`"
  apply hbad.1
  Hint "同じ整数を二つ足して 2 にするには、どの整数を選べばよいでしょうか。"
  Hint (hidden := true) "入力例　`refine ⟨1, ?_⟩`"
  refine ⟨1, ?_⟩
  Hint "選んだ整数を二度足した結果が 2 と一致することを確認します。"
  Hint (hidden := true) "入力例　`norm_num`"
  norm_num

Conclusion "
### 紙の証明
反例として `n = 2` を取ります。2 は 3 の倍数ではありません。したがって「2 は偶数かつ 3 の倍数である」という主張は偽で、その否定である前提は真です。

一方、`2 = 1 + 1` なので 2 は偶数です。よって結論「2 は偶数でも 3 の倍数でもない」は偽です。前提が真で結論が偽になる整数があるので、すべての整数でこの含意が成り立つという主張は誤りです。

`simp [h3]` で使ったのは「連言の右側が偽なら、左側の真偽にかかわらず連言全体が偽になる」という事実です。`h3` から `3 ∣ (2 : ℤ)` が偽だと分かるので、この段階では 2 が偶数かどうかを調べずに `hNotBoth` を示せます。

`h 2 hNotBoth` から得た連言の左側 `hbad.1` が偶数性を否定しています。第7問で確かめた通り、`¬ (P ∧ Q)` から一般に言えるのは `¬ P ∨ ¬ Q` です。
"
