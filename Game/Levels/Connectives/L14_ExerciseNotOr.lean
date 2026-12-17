import Game.Topics.Connectives

World "Connectives"
Level 14
Title "演習：4の倍数でも9の倍数でもないことを示す"

Introduction "
整数 `n` について、「`n` は偶数または 3 の倍数である」という主張全体を否定したのが仮定 `h` です。このとき `n` が 4 の倍数だったら、どちらの条件と矛盾しますか。9 の倍数だったらどうでしょうか。

第8問の `TextII.deMorganOr` を使い、仮定とゴールに現れる選言の否定をそれぞれ二つの条件に分けましょう。`rw [定理名] at h` は仮定 `h` を、`rw [定理名]` はゴールを書き換えます。
"

/-- 演習：4の倍数でも9の倍数でもないことを示す。 -/
Statement (n : ℤ) (h : ¬ (Even n ∨ 3 ∣ n)) : ¬ (4 ∣ n ∨ 9 ∣ n) := by
  Hint "仮定 `{h}` の中の「または」全体が否定されています。第8問の法則で、使える否定を二つ取り出せる形にしましょう。"
  Hint (hidden := true) "入力例　`rw [TextII.deMorganOr] at {h}`"
  rw [TextII.deMorganOr] at h
  Hint "ゴールにも選言の否定があります。同じ法則を今度はゴールに使います。"
  Hint (hidden := true) "入力例　`rw [TextII.deMorganOr]`"
  rw [TextII.deMorganOr]
  Hint "4 の倍数でないことと、9 の倍数でないことを別々に示します。"
  Hint (hidden := true) "入力例　`constructor`"
  constructor
  Hint "まず、`{n}` が 4 の倍数だと仮定して矛盾を目指します。"
  Hint (hidden := true) "入力例　`intro h4`"
  intro h4
  Hint "4 の倍数なら偶数です。仮定 `{h}` の左側と矛盾させるため、偶数性を示します。"
  Hint (hidden := true) "入力例　`apply {h}.1`"
  apply h.1
  Hint "4 の倍数という仮定から、整数の商と、`{n}` を 4 とその商の積で表す等式を取り出します。"
  Hint (hidden := true) "入力例　`rcases {h4} with ⟨k, hk⟩`"
  rcases h4 with ⟨k, hk⟩
  Hint "4 倍を同じ二つの数の和に分けます。一つ分は `{k}` の何倍でしょうか。"
  Hint (hidden := true) "入力例　`refine ⟨2 * {k}, ?_⟩`"
  refine ⟨2 * k, ?_⟩
  Hint "4 倍と、2 倍を二つ足した数が等しいことを、取り出した等式で確かめます。"
  Hint (hidden := true) "入力例　`omega`"
  omega
  Hint "次は、`{n}` が 9 の倍数だと仮定しましょう。"
  Hint (hidden := true) "入力例　`intro h9`"
  intro h9
  Hint "9 の倍数なら 3 の倍数でもあります。今度は `{h}` の右側と矛盾します。"
  Hint (hidden := true) "入力例　`apply {h}.2`"
  apply h.2
  Hint "9 の倍数という仮定から、9 で割った商とその等式を取り出しましょう。"
  Hint (hidden := true) "入力例　`rcases {h9} with ⟨k, hk⟩`"
  rcases h9 with ⟨k, hk⟩
  Hint "9 と `{k}` の積を 3 と整数の積に書き直します。新しい商は `{k}` の何倍でしょうか。"
  Hint (hidden := true) "入力例　`refine ⟨3 * {k}, ?_⟩`"
  refine ⟨3 * k, ?_⟩
  Hint "9 倍した数と、3 倍をさらに 3 倍した数が等しいことを確かめましょう。"
  Hint (hidden := true) "入力例　`omega`"
  omega

NewTheorem TextII.deMorganOr

Conclusion "
### 紙の証明
仮定と De Morgan の法則から、`n` は偶数でも 3 の倍数でもありません。

もし `n = 4 * k` なら、`n = 2 * k + 2 * k` なので `n` は偶数です。これは矛盾です。また、`n = 9 * k` なら、`n = 3 * (3 * k)` なので `n` は 3 の倍数です。これも矛盾です。したがって `n` は 4 の倍数でも 9 の倍数でもありません。

仮定を書き換えると二つの否定が使えるようになり、ゴールを書き換えると二つの否定をそれぞれ示すことになります。

### 紙で考える課題
仮定 `¬ (Even n ∨ 3 ∣ n)` と結論 `¬ (4 ∣ n ∨ 9 ∣ n)` を、それぞれ否定の範囲が分かる日本語で読みましょう。結論から仮定も導けるでしょうか。
"
