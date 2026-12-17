import Game.Topics.Implications

World "Implications"
Level 6
Title "反例：逆は真とは限らない"

Introduction "
「4 の倍数ならば偶数」の逆は「偶数ならば 4 の倍数」です。逆の前提が真で、結論が偽になる整数を探しましょう。一つ見つければ、すべての整数で逆が成り立つという主張を否定できます。
"

/-- 反例：逆は真とは限らない。 -/
Statement : ¬ (∀ n : ℤ, Even n → 4 ∣ n) := by
  Hint "すべての偶数が 4 の倍数だと仮定し、矛盾を目指します。"
  Hint (hidden := true) "入力例　`intro h`"
  intro h
  Hint (strict := true) "4 の倍数ではない偶数を探しましょう。選んだ整数が同じ整数の和で書けることを示すと、偶数性の証明が得られます。"
  Hint (hidden := true) (strict := true) "入力例　`have he : Even (2 : ℤ) := ⟨1, rfl⟩`"
  have he : Even (2 : ℤ) := ⟨1, rfl⟩
  Hint (strict := true) "仮定 `{h}` に、選んだ整数と偶数性の証明 `{he}` を渡しましょう。どんな整除の主張が出てきますか。"
  Hint (hidden := true) (strict := true) "入力例　`have h4 : (4 : ℤ) ∣ 2 := {h} 2 {he}`"
  have h4 : (4 : ℤ) ∣ 2 := h 2 he
  Hint "選んだ整数は 4 で割り切れないはずです。仮定 `{h4}` の整除を計算して矛盾を確かめます。"
  Hint (hidden := true) "入力例　`norm_num at {h4}`"
  norm_num at h4

Conclusion "
### 紙の証明
`n = 2` を取ります。`2 = 1 + 1` なので 2 は偶数ですが、4 で割ると余りが 2 です。逆の前提は真で、結論は偽です。したがって、すべての偶数が 4 の倍数だとはいえません。
"
