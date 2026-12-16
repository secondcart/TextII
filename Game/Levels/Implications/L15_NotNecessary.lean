import Game.Topics.Implications

World "Implications"
Level 15
Title "必要条件ではない"

Introduction "
必要性を確かめるには、矢印を逆にして考えます。n = 2 のとき n² = 4 ですが n は4の倍数ではありません。
"

/-- 必要条件ではない。 -/
Statement : ¬ (∀ n : ℤ, 4 ∣ n ^ 2 → 4 ∣ n) := by
  Hint (strict := true) "逆の含意も常に正しいと仮定し、二乗すると初めて 4 の倍数になる整数を探します。"
  Hint (hidden := true) (strict := true) "入力例　`intro h`"
  intro h
  Hint (strict := true) "2 を選びます。二乗すると 4 なので、商 1 で割り切れます。"
  Hint (hidden := true) (strict := true) "入力例　`have hs : (4 : ℤ) ∣ (2 : ℤ) ^ 2 := ⟨1, rfl⟩`"
  have hs : (4 : ℤ) ∣ (2 : ℤ) ^ 2 := ⟨1, rfl⟩
  Hint (strict := true) "仮定に 2 と今の割り切れる証明を渡すと、元の 2 まで 4 の倍数になります。"
  Hint (hidden := true) (strict := true) "入力例　`have h4 : (4 : ℤ) ∣ 2 := {h} 2 {hs}`"
  have h4 : (4 : ℤ) ∣ 2 := h 2 hs
  Hint (strict := true) "4 は 2 を割り切れません。得られた仮定を数値で検査します。"
  Hint (hidden := true) (strict := true) "入力例　`norm_num at {h4}`"
  norm_num at h4

Conclusion "
### 紙の証明
n = 2 とすると n² = 4 は 4 で割り切れますが、2 は 4 で割り切れません。「すべての整数で成立する」という主張を否定するには、これ一つで十分です。
"
