import Game.Topics.Implications

World "Implications"
Level 6
Title "反例：逆は真とは限らない"

Introduction "
4の倍数ならば偶数ですが、その逆は一般に偽です。n = 2 は偶数なのに4の倍数ではありません。裏も同じ反例で偽になります。
"

/-- 反例：逆は真とは限らない。 -/
Statement : ¬ (∀ n : ℤ, Even n → 4 ∣ n) := by
  Hint (strict := true) "すべての偶数が 4 の倍数だと仮定し、偶数の中から反例を探します。"
  Hint (hidden := true) (strict := true) "入力例　`intro h`"
  intro h
  Hint (strict := true) "2 は 1 と 1 の和です。まず反例が前提を満たすと示します。"
  Hint (hidden := true) (strict := true) "入力例　`have he : Even (2 : ℤ) := ⟨1, rfl⟩`"
  have he : Even (2 : ℤ) := ⟨1, rfl⟩
  Hint (strict := true) "すべての偶数に関する仮定を 2 に使うと、4 が 2 を割り切るはずです。"
  Hint (hidden := true) (strict := true) "入力例　`have h4 : (4 : ℤ) ∣ 2 := {h} 2 {he}`"
  have h4 : (4 : ℤ) ∣ 2 := h 2 he
  Hint (strict := true) "2 を 4 で割っても余りは 0 になりません。得られた仮定を計算しましょう。"
  Hint (hidden := true) (strict := true) "入力例　`norm_num at {h4}`"
  norm_num at h4

Conclusion "
### 証明を振り返る
2 = 1 + 1 なので 2 は偶数です。一方、2 を 4 で割った余りは 2 です。前提が真で結論が偽になる整数が一つあるので、すべての偶数が 4 の倍数だとは言えません。
"
