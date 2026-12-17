import Game.Topics.Connectives

World "Connectives"
Level 12
Title "演習：偶数かつ3の倍数"

Introduction "
ここからの4問では、整数 `n` について `Even n` と `3 ∣ n` を扱います。前者を `P(n)`、後者を `Q(n)` と書きます。

まず `P(n) ∧ Q(n)` を日本語で読んでみましょう。Lean では `he` と `h3` を使って二つの条件を組み合わせます。
"

/-- 演習：偶数かつ3の倍数。 -/
Statement (n : ℤ) (he : Even n) (h3 : 3 ∣ n) : Even n ∧ 3 ∣ n := by
  Hint "二つの仮定は結論の連言の左右に対応します。まず結論を分けます。"
  Hint (hidden := true) "入力例　`constructor`"
  constructor
  Hint "左の条件は n の偶数性です。偶数だという仮定を使います。"
  Hint (hidden := true) "入力例　`exact {he}`"
  exact he
  Hint "右の条件は 3 が n を割り切ることです。残る仮定が使えます。"
  Hint (hidden := true) "入力例　`exact {h3}`"
  exact h3

Conclusion "
### 紙の証明
仮定から `n` が偶数であることと、3 が `n` を割り切ることが分かります。二つの証明を左右の順に組にすれば、連言が得られます。

第2問で見た `And.intro` を使えば、`exact And.intro he h3` とも書けます。

### 紙で考える課題
`P(n) ∧ Q(n)`、すなわち `Even n ∧ 3 ∣ n` を日本語で読みましょう。これが成り立つ整数を一つ挙げて、両方の条件を確かめましょう。
"
