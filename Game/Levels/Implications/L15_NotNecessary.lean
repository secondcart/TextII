import Game.Topics.Implications

World "Implications"
Level 15
Title "必要条件ではない"

Introduction "
「`n` が 4 の倍数であること」が「`n²` が 4 の倍数であること」の必要条件なら、第14問の逆も常に成り立つはずです。逆の前提が真で結論が偽になる整数を探しましょう。
"

/-- 必要条件ではない。 -/
Statement : ¬ (∀ n : ℤ, 4 ∣ n ^ 2 → 4 ∣ n) := by
  Hint "まず、平方が 4 の倍数なら元の整数も 4 の倍数だと仮定します。"
  Hint (hidden := true) "入力例　`intro h`"
  intro h
  Hint (strict := true) "4 で割り切れない整数のうち、平方が 4 で割り切れるものはありますか。選んだ整数の平方を 4 と商の積で表しましょう。"
  Hint (hidden := true) (strict := true) "入力例　`have hs : (4 : ℤ) ∣ (2 : ℤ) ^ 2 := ⟨1, rfl⟩`"
  have hs : (4 : ℤ) ∣ (2 : ℤ) ^ 2 := ⟨1, rfl⟩
  Hint (strict := true) "仮定 `{h}` に、選んだ整数とその平方についての証明 `{hs}` を渡します。元の整数について何が従いますか。"
  Hint (hidden := true) (strict := true) "入力例　`have h4 : (4 : ℤ) ∣ 2 := {h} 2 {hs}`"
  have h4 : (4 : ℤ) ∣ 2 := h 2 hs
  Hint "得られた `{h4}` は、選んだ整数が 4 で割り切れると主張しています。計算して矛盾を確かめましょう。"
  Hint (hidden := true) "入力例　`norm_num at {h4}`"
  norm_num at h4

Conclusion "
### 紙の証明
`n = 2` とすると `n² = 4` は 4 で割り切れますが、2 は 4 で割り切れません。これで、第14問の逆がすべての整数について成り立つという主張に反例が見つかりました。

### 紙で考える課題
`4 ∣ n` は `4 ∣ n ^ 2` のどんな条件ですか。第14問と今回の結果を「十分条件」「必要条件」の両方を使って一文にまとめ、今回とは別の反例も一つ挙げましょう。
"
