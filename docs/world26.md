# 第26ワールド：整数・有理数・実数の構成

第39回、Math215 第II巻第26章（本文258〜267ページ）、演習26.3(1)〜(6)。

整数は自然数の順序対、有理数は標準の整数の組、実数は標準の有理数の Cauchy 列からなる商型として構成する。環・体・順序・完備性の完全な実装ではない。

代表元に対する演算と同値関係を保つ証明を先に作り、Quotient.liftOn₂ で商型上の演算にする。平方根の切断の上限不存在は平方が2の有理数はないという仮定の下で証明する。

整列済みの既存ワールドは変更しない。新しい操作は linear_combination と field_simp。

## 1. 形式的な差の同値性

形式的な差の同値性。定義と既習の定理を一つずつ使いましょう。

```lean

example : TextII.intRel (3, 1) (5, 3) := by
  change 3 + 3 = 1 + 5
  norm_num

```



## 2. 整数の関係：反射性

整数の関係：反射性。定義と既習の定理を一つずつ使いましょう。

```lean

example (p : TextII.IntPair) : TextII.intRel p p := by
  change p.1 + p.2 = p.2 + p.1
  exact Nat.add_comm p.1 p.2

```



## 3. 整数の関係：対称性

整数の関係：対称性。定義と既習の定理を一つずつ使いましょう。

```lean

example (p q : TextII.IntPair) (h : TextII.intRel p q) : TextII.intRel q p := by
  change p.1 + q.2 = p.2 + q.1 at h
  change q.1 + p.2 = q.2 + p.1
  omega

```



## 4. 整数の関係：推移性

中間の代表元の成分を消去することで推移性を示します。整数の引き算はまだ使いません。

```lean

example (p q r : TextII.IntPair) (hpq : TextII.intRel p q) (hqr : TextII.intRel q r) : TextII.intRel p r := by
  change p.1 + q.2 = p.2 + q.1 at hpq
  change q.1 + r.2 = q.2 + r.1 at hqr
  change p.1 + r.2 = p.2 + r.1
  omega

```



## 5. 同値関係から商型の等号

intSetoid は反射性・対称性・推移性をまとめ、MyInt はその Quotient です。mkInt は代表元から同値類を作ります。

```lean

example (p q : TextII.IntPair) (h : TextII.intRel p q) : TextII.mkInt p = TextII.mkInt q := by
  exact Quotient.sound h

```



## 6. 商型の等号から同値関係

商型の等号から同値関係。定義と既習の定理を一つずつ使いましょう。

```lean

example (p q : TextII.IntPair) (h : TextII.mkInt p = TextII.mkInt q) : TextII.intRel p q := by
  exact Quotient.exact h

```



## 7. 演習26.3(1)-A：整数2の二つの表現

演習26.3(1)-A：整数2の二つの表現。定義と既習の定理を一つずつ使いましょう。

```lean

example : TextII.mkInt (3, 1) = TextII.mkInt (5, 3) := by
  apply TextII.intMkEqOfRel
  exact TextII.intPairExample

```



## 8. 演習26.3(1)-B：整数−3の二つの表現

演習26.3(1)-B：整数−3の二つの表現。定義と既習の定理を一つずつ使いましょう。

```lean

example : TextII.mkInt (0, 3) = TextII.mkInt (2, 5) := by
  apply TextII.intMkEqOfRel
  change 0 + 5 = 3 + 2
  norm_num

```



## 9. 整数加法は代表元によらない

整数加法は代表元によらない。定義と既習の定理を一つずつ使いましょう。

```lean

example (p q p' q' : TextII.IntPair) (hp : TextII.intRel p p') (hq : TextII.intRel q q') : TextII.intRel (TextII.intAddPair p q) (TextII.intAddPair p' q') := by
  change p.1 + p'.2 = p.2 + p'.1 at hp
  change q.1 + q'.2 = q.2 + q'.1 at hq
  change (p.1 + q.1) + (p'.2 + q'.2) = (p.2 + q.2) + (p'.1 + q'.1)
  omega

```



## 10. 商型上の加法の計算

intAdd は Quotient.liftOn₂ を使い、intAddRespect を根拠に加法を定義しています。代表元での計算規則を確かめます。

```lean

example : TextII.intAdd (TextII.mkInt (3, 1)) (TextII.mkInt (4, 1)) = TextII.mkInt (7, 2) := by
  rfl

```



## 11. 加法の結果を整数5として表す

加法の結果を整数5として表す。定義と既習の定理を一つずつ使いましょう。

```lean

example : TextII.intAdd (TextII.mkInt (3, 1)) (TextII.mkInt (4, 1)) = TextII.mkInt (5, 0) := by
  rw [TextII.intAddMk]
  apply TextII.intMkEqOfRel
  change 7 + 0 = 2 + 5
  norm_num

```



## 12. 演習26.3(2)-A：第一代表元の取り替え

積を含む等式では分配法則による整理と、同値関係の書き換えを分けます。

```lean

example (p p' q : TextII.IntPair) (h : TextII.intRel p p') : TextII.intRel (TextII.intMulPair p q) (TextII.intMulPair p' q) := by
  change p.1 + p'.2 = p.2 + p'.1 at h
  change (p.1 * q.1 + p.2 * q.2) + (p'.1 * q.2 + p'.2 * q.1) = (p.1 * q.2 + p.2 * q.1) + (p'.1 * q.1 + p'.2 * q.2)
  have hl : (p.1 * q.1 + p.2 * q.2) + (p'.1 * q.2 + p'.2 * q.1) = (p.1 + p'.2) * q.1 + (p.2 + p'.1) * q.2 := by ring
  have hr : (p.1 * q.2 + p.2 * q.1) + (p'.1 * q.1 + p'.2 * q.2) = (p.2 + p'.1) * q.1 + (p.1 + p'.2) * q.2 := by ring
  rw [hl, hr, h]

```



## 13. 代表元の乗法は可換

代表元の乗法は可換。定義と既習の定理を一つずつ使いましょう。

```lean

example (p q : TextII.IntPair) : TextII.intMulPair p q = TextII.intMulPair q p := by
  apply Prod.ext
  change p.1 * q.1 + p.2 * q.2 = q.1 * p.1 + q.2 * p.2
  ring
  change p.1 * q.2 + p.2 * q.1 = q.1 * p.2 + q.2 * p.1
  ring

```



## 14. 演習26.3(2)-B：両方の代表元を取り替える

演習26.3(2)-B：両方の代表元を取り替える。定義と既習の定理を一つずつ使いましょう。

```lean

example (p q p' q' : TextII.IntPair) (hp : TextII.intRel p p') (hq : TextII.intRel q q') : TextII.intRel (TextII.intMulPair p q) (TextII.intMulPair p' q') := by
  apply TextII.intRelTrans _ (TextII.intMulPair p' q) _
  exact TextII.intMulLeft p p' q hp
  rw [TextII.intMulPairComm p' q, TextII.intMulPairComm p' q']
  exact TextII.intMulLeft q q' p' hq

```



## 15. 商型上の乗法の計算

商型上の乗法の計算。定義と既習の定理を一つずつ使いましょう。

```lean

example : TextII.intMul (TextII.mkInt (3, 1)) (TextII.mkInt (0, 3)) = TextII.mkInt (3, 9) := by
  rfl

```



## 16. 符号の反転も代表元によらない

符号の反転も代表元によらない。定義と既習の定理を一つずつ使いましょう。

```lean

example (p q : TextII.IntPair) (h : TextII.intRel p q) : TextII.intRel (p.2, p.1) (q.2, q.1) := by
  change p.1 + q.2 = p.2 + q.1 at h
  change p.2 + q.1 = p.1 + q.2
  exact h.symm

```



## 17. 整数の符号を反転する

整数の符号を反転する。定義と既習の定理を一つずつ使いましょう。

```lean

example : TextII.intNeg (TextII.mkInt (3, 1)) = TextII.mkInt (1, 3) := by
  rfl

```



## 18. 分母の非零条件

分母の非零条件。定義と既習の定理を一つずつ使いましょう。

```lean

example (p : TextII.RatPair) : p.2.val ≠ 0 := by
  exact p.2.property

```



## 19. 有理数の関係：反射性

有理数の関係：反射性。定義と既習の定理を一つずつ使いましょう。

```lean

example (p : TextII.RatPair) : TextII.ratRel p p := by
  change p.1 * p.2.val = p.2.val * p.1
  ring

```



## 20. 有理数の関係：対称性

linear_combination は等式の左辺と右辺の差を指定した係数倍して足す操作です。ここでは仮定の差の符号を反転します。

```lean

example (p q : TextII.RatPair) (h : TextII.ratRel p q) : TextII.ratRel q p := by
  change p.1 * q.2.val = p.2.val * q.1 at h
  change q.1 * p.2.val = q.2.val * p.1
  linear_combination -h

```



## 21. 有理数の関係：非零分母による消去

有理数の関係：非零分母による消去。定義と既習の定理を一つずつ使いましょう。

```lean

example (p q r : TextII.RatPair) (hp : TextII.ratRel p q) (hq : TextII.ratRel q r) : TextII.ratRel p r := by
  change p.1 * q.2.val = p.2.val * q.1 at hp
  change q.1 * r.2.val = q.2.val * r.1 at hq
  change p.1 * r.2.val = p.2.val * r.1
  apply mul_right_cancel₀ q.2.property
  linear_combination r.2.val * hp + p.2.val * hq

```



## 22. 演習26.3(3)-A：1/2と2/4の一致

ratSetoid は非零分母に制限した同値関係をまとめます。MyRat はその商型です。

```lean

example : TextII.mkRat (TextII.frac 1 2 (by norm_num)) = TextII.mkRat (TextII.frac 2 4 (by norm_num)) := by
  apply Quotient.sound
  change (1 : ℤ) * 4 = 2 * 2
  norm_num

```



## 23. 反例の準備：第一の関係

反例の準備：第一の関係。定義と既習の定理を一つずつ使いましょう。

```lean

example : TextII.rawRatRel (1, 1) (0, 0) := by
  change (1 : ℤ) * 0 = 1 * 0
  norm_num

```



## 24. 反例の準備：第二の関係

反例の準備：第二の関係。定義と既習の定理を一つずつ使いましょう。

```lean

example : TextII.rawRatRel (0, 0) (2, 1) := by
  change (0 : ℤ) * 1 = 0 * 2
  norm_num

```



## 25. 演習26.3(3)-B：分母零を許すと推移性が壊れる

演習26.3(3)-B：分母零を許すと推移性が壊れる。定義と既習の定理を一つずつ使いましょう。

```lean

example : ¬ TextII.RelTrans TextII.rawRatRel := by
  intro h
  have he := h (1, 1) (0, 0) (2, 1) TextII.rawRatFirst TextII.rawRatSecond
  change (1 : ℤ) * 1 = 1 * 2 at he
  norm_num at he

```



## 26. 発展：有理数の加法と第一代表元

発展：有理数の加法と第一代表元。定義と既習の定理を一つずつ使いましょう。

```lean

example (p p' q : TextII.RatPair) (hp : TextII.ratRel p p') : TextII.ratRel (TextII.ratAddPair p q) (TextII.ratAddPair p' q) := by
  change p.1 * p'.2.val = p.2.val * p'.1 at hp
  change (p.1 * q.2.val + p.2.val * q.1) * (p'.2.val * q.2.val) = (p.2.val * q.2.val) * (p'.1 * q.2.val + p'.2.val * q.1)
  linear_combination (q.2.val ^ 2) * hp

```



## 27. 発展：有理数の加法と第二代表元

発展：有理数の加法と第二代表元。定義と既習の定理を一つずつ使いましょう。

```lean

example (p q q' : TextII.RatPair) (hq : TextII.ratRel q q') : TextII.ratRel (TextII.ratAddPair p q) (TextII.ratAddPair p q') := by
  change q.1 * q'.2.val = q.2.val * q'.1 at hq
  change (p.1 * q.2.val + p.2.val * q.1) * (p.2.val * q'.2.val) = (p.2.val * q.2.val) * (p.1 * q'.2.val + p.2.val * q'.1)
  linear_combination (p.2.val ^ 2) * hq

```



## 28. 有理数の加法は代表元によらない

有理数の加法は代表元によらない。定義と既習の定理を一つずつ使いましょう。

```lean

example (p q p' q' : TextII.RatPair) (hp : TextII.ratRel p p') (hq : TextII.ratRel q q') : TextII.ratRel (TextII.ratAddPair p q) (TextII.ratAddPair p' q') := by
  apply TextII.ratRelTrans _ (TextII.ratAddPair p' q) _
  exact TextII.ratAddLeft p p' q hp
  exact TextII.ratAddRight p' q q' hq

```



## 29. 発展：有理数の乗法と第一代表元

発展：有理数の乗法と第一代表元。定義と既習の定理を一つずつ使いましょう。

```lean

example (p p' q : TextII.RatPair) (hp : TextII.ratRel p p') : TextII.ratRel (TextII.ratMulPair p q) (TextII.ratMulPair p' q) := by
  change p.1 * p'.2.val = p.2.val * p'.1 at hp
  change (p.1 * q.1) * (p'.2.val * q.2.val) = (p.2.val * q.2.val) * (p'.1 * q.1)
  linear_combination (q.1 * q.2.val) * hp

```



## 30. 発展：有理数の乗法と第二代表元

発展：有理数の乗法と第二代表元。定義と既習の定理を一つずつ使いましょう。

```lean

example (p q q' : TextII.RatPair) (hq : TextII.ratRel q q') : TextII.ratRel (TextII.ratMulPair p q) (TextII.ratMulPair p q') := by
  change q.1 * q'.2.val = q.2.val * q'.1 at hq
  change (p.1 * q.1) * (p.2.val * q'.2.val) = (p.2.val * q.2.val) * (p.1 * q'.1)
  linear_combination (p.1 * p.2.val) * hq

```



## 31. 有理数の乗法は代表元によらない

有理数の乗法は代表元によらない。定義と既習の定理を一つずつ使いましょう。

```lean

example (p q p' q' : TextII.RatPair) (hp : TextII.ratRel p p') (hq : TextII.ratRel q q') : TextII.ratRel (TextII.ratMulPair p q) (TextII.ratMulPair p' q') := by
  apply TextII.ratRelTrans _ (TextII.ratMulPair p' q) _
  exact TextII.ratMulLeft p p' q hp
  exact TextII.ratMulRight p' q q' hq

```



## 32. 商型上の有理数：1/2+1/2

商型上の有理数：1/2+1/2。定義と既習の定理を一つずつ使いましょう。

```lean

example : TextII.ratAdd (TextII.mkRat (TextII.frac 1 2 (by norm_num))) (TextII.mkRat (TextII.frac 1 2 (by norm_num))) = TextII.mkRat (TextII.frac 1 1 (by norm_num)) := by
  apply Quotient.sound
  change (4 : ℤ) * 1 = 4 * 1
  norm_num

```



## 33. 商型上の有理数：1/2×2/1

商型上の有理数：1/2×2/1。定義と既習の定理を一つずつ使いましょう。

```lean

example : TextII.ratMul (TextII.mkRat (TextII.frac 1 2 (by norm_num))) (TextII.mkRat (TextII.frac 2 1 (by norm_num))) = TextII.mkRat (TextII.frac 1 1 (by norm_num)) := by
  apply Quotient.sound
  change (2 : ℤ) * 1 = 2 * 1
  norm_num

```



## 34. 定数列はCauchy列

定数列はCauchy列。定義と既習の定理を一つずつ使いましょう。

```lean

example (a : ℚ) : TextII.RatCauchy (fun _ => a) := by
  intro ε hε
  refine ⟨0, ?_⟩
  intro m n hm hn
  change |a - a| < ε
  simp only [sub_self, abs_zero]
  exact hε

```



## 35. Cauchy列の関係：反射性

Cauchy列の関係：反射性。定義と既習の定理を一つずつ使いましょう。

```lean

example (q : TextII.CauchySeq) : TextII.seqRel q q := by
  intro ε hε
  refine ⟨0, ?_⟩
  intro n hn
  simp only [sub_self, abs_zero]
  exact hε

```



## 36. Cauchy列の関係：対称性

Cauchy列の関係：対称性。定義と既習の定理を一つずつ使いましょう。

```lean

example (q r : TextII.CauchySeq) (h : TextII.seqRel q r) : TextII.seqRel r q := by
  intro ε hε
  rcases h ε hε with ⟨N, hN⟩
  refine ⟨N, ?_⟩
  intro n hn
  rw [abs_sub_comm (r.val n) (q.val n)]
  exact hN n hn

```



## 37. 誤差を半分ずつに分ける

誤差を半分ずつに分ける。定義と既習の定理を一つずつ使いましょう。

```lean

example (a b c ε : ℚ) (ha : |a - b| < ε / 2) (hb : |b - c| < ε / 2) : |a - c| < ε := by
  have ht := abs_sub_le a b c
  linarith

```



## 38. Cauchy列の関係：推移性

Cauchy列の関係：推移性。定義と既習の定理を一つずつ使いましょう。

```lean

example (q r s : TextII.CauchySeq) (hqr : TextII.seqRel q r) (hrs : TextII.seqRel r s) : TextII.seqRel q s := by
  intro ε hε
  have hh : 0 < ε / 2 := by linarith
  rcases hqr (ε / 2) hh with ⟨N₁, h₁⟩
  rcases hrs (ε / 2) hh with ⟨N₂, h₂⟩
  refine ⟨max N₁ N₂, ?_⟩
  intro n hn
  have ha := h₁ n (le_trans (le_max_left N₁ N₂) hn)
  have hb := h₂ n (le_trans (le_max_right N₁ N₂) hn)
  exact TextII.halfErrorBound (q.val n) (r.val n) (s.val n) ε ha hb

```



## 39. Cauchy列の同値性から商型の等号

seqSetoid は列の同値関係をまとめた Setoid です。MyReal はその商型で、実数の順序や完備性をまだ実装していません。

```lean

example (q r : TextII.CauchySeq) (h : TextII.seqRel q r) : TextII.mkReal q = TextII.mkReal r := by
  exact Quotient.sound h

```



## 40. 逆数は任意の正の誤差より小さくなる

逆数は任意の正の誤差より小さくなる。定義と既習の定理を一つずつ使いましょう。

```lean

example (ε : ℚ) (hε : 0 < ε) : ∃ N : ℕ, ∀ n : ℕ, N ≤ n → |TextII.recip n| < ε := by
  rcases exists_nat_gt (1 / ε) with ⟨N, hN⟩
  refine ⟨N, ?_⟩
  intro n hn
  have hc : (N : ℚ) ≤ (n : ℚ) := by exact_mod_cast hn
  have hd : 0 < (n : ℚ) + 1 := by positivity
  have hpos : 0 ≤ TextII.recip n := by unfold TextII.recip; positivity
  rw [abs_of_nonneg hpos]
  unfold TextII.recip
  apply (div_lt_iff₀ hd).mpr
  have he := (div_lt_iff₀ hε).mp hN
  nlinarith [mul_nonneg hε.le (show 0 ≤ (n : ℚ) - (N : ℚ) by linarith)]

```



## 41. 例26.1：1に近づく列はCauchy列

例26.1：1に近づく列はCauchy列。定義と既習の定理を一つずつ使いましょう。

```lean

example : TextII.RatCauchy TextII.nearOne := by
  intro ε hε
  rcases TextII.recipSmall (ε / 2) (by linarith) with ⟨N, hN⟩
  refine ⟨N, ?_⟩
  intro m n hm hn
  have ha := hN m hm
  have hb := hN n hn
  have he : TextII.nearOne m - TextII.nearOne n = TextII.recip m - TextII.recip n := by unfold TextII.nearOne; ring
  rw [he]
  have ht := abs_sub_le (TextII.recip m) 0 (TextII.recip n)
  rw [sub_zero, zero_sub, abs_neg] at ht
  linarith

```



## 42. 例26.1：定数列1と近似列は同値

例26.1：定数列1と近似列は同値。定義と既習の定理を一つずつ使いましょう。

```lean

example : TextII.seqRel (TextII.constSeq 1) TextII.nearOneSeq := by
  intro ε hε
  rcases TextII.recipSmall ε hε with ⟨N, hN⟩
  refine ⟨N, ?_⟩
  intro n hn
  change |1 - (1 + TextII.recip n)| < ε
  have he : 1 - (1 + TextII.recip n) = -TextII.recip n := by ring
  rw [he, abs_neg]
  exact hN n hn

```



## 43. 異なるCauchy列が同じ実数を表す

異なるCauchy列が同じ実数を表す。定義と既習の定理を一つずつ使いましょう。

```lean

example : TextII.mkReal (TextII.constSeq 1) = TextII.mkReal TextII.nearOneSeq := by
  exact TextII.seqMkEq _ _ TextII.nearOneRel

```



## 44. 演習26.3(4)：異なる定数列は同値でない

演習26.3(4)：異なる定数列は同値でない。定義と既習の定理を一つずつ使いましょう。

```lean

example (q r : ℚ) (hne : q ≠ r) : ¬ TextII.seqRel (TextII.constSeq q) (TextII.constSeq r) := by
  intro h
  have hd : q - r ≠ 0 := sub_ne_zero.mpr hne
  have hp : 0 < |q - r| := abs_pos.mpr hd
  rcases h |q - r| hp with ⟨N, hN⟩
  have he := hN N (le_refl N)
  change |q - r| < |q - r| at he
  exact (lt_irrefl _) he

```



## 45. 有理数の切断：非空

有理数の切断：非空。定義と既習の定理を一つずつ使いましょう。

```lean

example (r : ℚ) : (TextII.rationalCut r).Nonempty := by
  refine ⟨r - 1, ?_⟩
  change r - 1 < r
  linarith

```



## 46. 有理数の切断：全体ではない

有理数の切断：全体ではない。定義と既習の定理を一つずつ使いましょう。

```lean

example (r : ℚ) : ∃ x : ℚ, x ∉ TextII.rationalCut r := by
  refine ⟨r, ?_⟩
  change ¬ r < r
  exact lt_irrefl r

```



## 47. 有理数の切断：下方閉性

有理数の切断：下方閉性。定義と既習の定理を一つずつ使いましょう。

```lean

example (r : ℚ) : ∀ x ∈ TextII.rationalCut r, ∀ y : ℚ, y < x → y ∈ TextII.rationalCut r := by
  intro x hx y hy
  change x < r at hx
  change y < r
  exact lt_trans hy hx

```



## 48. 有理数の切断：さらに大きい元

有理数の切断：さらに大きい元。定義と既習の定理を一つずつ使いましょう。

```lean

example (r : ℚ) : ∀ x ∈ TextII.rationalCut r, ∃ y ∈ TextII.rationalCut r, x < y := by
  intro x hx
  change x < r at hx
  refine ⟨(x + r) / 2, ?_, ?_⟩
  change (x + r) / 2 < r
  linarith
  linarith

```



## 49. 例26.2：四条件を組み合わせる

例26.2：四条件を組み合わせる。定義と既習の定理を一つずつ使いましょう。

```lean

example (r : ℚ) : TextII.IsCut (TextII.rationalCut r) := by
  exact ⟨TextII.rationalCutNonempty r, TextII.rationalCutProper r, TextII.rationalCutDownward r, TextII.rationalCutLarger r⟩

```



## 50. 演習26.3(5)-A：2未満の集合に最大元がない

演習26.3(5)-A：2未満の集合に最大元がない。定義と既習の定理を一つずつ使いましょう。

```lean

example : ∀ x ∈ TextII.rationalCut 2, ∃ y ∈ TextII.rationalCut 2, x < y := by
  exact TextII.rationalCutLarger 2

```



## 51. 演習26.3(5)-B：閉じた下方集合は切断でない

演習26.3(5)-B：閉じた下方集合は切断でない。定義と既習の定理を一つずつ使いましょう。

```lean

example (r : ℚ) : ¬ TextII.IsCut {q : ℚ | q ≤ r} := by
  intro h
  have hr : r ∈ ({q : ℚ | q ≤ r} : Set ℚ) := le_refl r
  rcases h.2.2.2 r hr with ⟨y, hy, hlt⟩
  change y ≤ r at hy
  exact (not_lt_of_ge hy) hlt

```



## 52. 平方根の切断：非空

平方根の切断：非空。定義と既習の定理を一つずつ使いましょう。

```lean

example : TextII.sqrtCut.Nonempty := by
  refine ⟨0, ?_⟩
  change (0 : ℚ) ≤ 0 ∨ (0 : ℚ) ^ 2 < 2
  left
  exact le_refl 0

```



## 53. 平方根の切断：真部分集合

平方根の切断：真部分集合。定義と既習の定理を一つずつ使いましょう。

```lean

example : ∃ x : ℚ, x ∉ TextII.sqrtCut := by
  refine ⟨2, ?_⟩
  change ¬ ((2 : ℚ) ≤ 0 ∨ (2 : ℚ) ^ 2 < 2)
  norm_num

```



## 54. 演習26.3(6)：平方根の切断は下に閉じている

演習26.3(6)：平方根の切断は下に閉じている。定義と既習の定理を一つずつ使いましょう。

```lean

example : ∀ x ∈ TextII.sqrtCut, ∀ y : ℚ, y < x → y ∈ TextII.sqrtCut := by
  intro x hx y hy
  change x ≤ 0 ∨ x ^ 2 < 2 at hx
  change y ≤ 0 ∨ y ^ 2 < 2
  by_cases h : y ≤ 0
  exact Or.inl h
  right
  have hx0 : 0 < x := by linarith
  have hs := hx.resolve_left (not_le_of_gt hx0)
  nlinarith [mul_pos (show 0 < x - y by linarith) (show 0 < x + y by linarith)]

```



## 55. 発展：更新式と元の差

field_simp は分母を払うタクティクです。非零分母を確認してから ring で整理します。

```lean

example (q : ℚ) (h : 0 < q) : TextII.sqrtStep q - q = (2 - q ^ 2) / (q + 2) := by
  have hd : q + 2 ≠ 0 := by linarith
  unfold TextII.sqrtStep
  field_simp [hd] <;> ring

```



## 56. 発展：更新式の平方

発展：更新式の平方。定義と既習の定理を一つずつ使いましょう。

```lean

example (q : ℚ) (h : 0 < q) : (TextII.sqrtStep q) ^ 2 - 2 = 2 * (q ^ 2 - 2) / (q + 2) ^ 2 := by
  have hd : q + 2 ≠ 0 := by linarith
  unfold TextII.sqrtStep
  field_simp [hd] <;> ring

```



## 57. 更新式は元より大きい

更新式は元より大きい。定義と既習の定理を一つずつ使いましょう。

```lean

example (q : ℚ) (h : 0 < q) (hs : q ^ 2 < 2) : q < TextII.sqrtStep q := by
  have he := TextII.sqrtStepDiff q h
  have hp : 0 < (2 - q ^ 2) / (q + 2) := div_pos (by linarith) (by linarith)
  linarith

```



## 58. 更新式の平方も2未満

更新式の平方も2未満。定義と既習の定理を一つずつ使いましょう。

```lean

example (q : ℚ) (h : 0 < q) (hs : q ^ 2 < 2) : (TextII.sqrtStep q) ^ 2 < 2 := by
  have he := TextII.sqrtStepSquare q h
  have hn : 2 * (q ^ 2 - 2) / (q + 2) ^ 2 < 0 := div_neg_of_neg_of_pos (by linarith) (by positivity)
  linarith

```



## 59. 平方根の切断には最大元がない

平方根の切断には最大元がない。定義と既習の定理を一つずつ使いましょう。

```lean

example : ∀ q ∈ TextII.sqrtCut, ∃ r ∈ TextII.sqrtCut, q < r := by
  intro q hq
  change q ≤ 0 ∨ q ^ 2 < 2 at hq
  by_cases h : q ≤ 0
  refine ⟨1, ?_, ?_⟩
  change (1 : ℚ) ≤ 0 ∨ (1 : ℚ) ^ 2 < 2
  norm_num
  linarith
  have hp : 0 < q := lt_of_not_ge h
  have hs := hq.resolve_left h
  refine ⟨TextII.sqrtStep q, ?_, ?_⟩
  change TextII.sqrtStep q ≤ 0 ∨ (TextII.sqrtStep q) ^ 2 < 2
  exact Or.inr (TextII.sqrtStepBelow q hp hs)
  exact TextII.sqrtStepLarger q hp hs

```



## 60. 平方根2に対応するDedekind切断

平方根2に対応するDedekind切断。定義と既習の定理を一つずつ使いましょう。

```lean

example : TextII.IsCut TextII.sqrtCut := by
  exact ⟨TextII.sqrtCutNonempty, TextII.sqrtCutProper, TextII.sqrtCutDownward, TextII.sqrtCutLarger⟩

```



## 61. 有理数の切断：上界の条件

有理数の切断：上界の条件。定義と既習の定理を一つずつ使いましょう。

```lean

example (s : ℚ) (hs : 0 < s) (hsq : 2 < s ^ 2) : ∀ x ∈ TextII.sqrtCut, x ≤ s := by
  intro x hx
  change x ≤ 0 ∨ x ^ 2 < 2 at hx
  rcases hx with h | h
  linarith
  by_contra hn
  have hlt : s < x := lt_of_not_ge hn
  nlinarith [mul_pos (show 0 < x - s by linarith) (show 0 < x + s by linarith)]

```



## 62. 平方が2より大きいときの更新式

平方が2より大きいときの更新式。定義と既習の定理を一つずつ使いましょう。

```lean

example (s : ℚ) (hs : 0 < s) (hsq : 2 < s ^ 2) : 0 < TextII.sqrtStep s ∧ TextII.sqrtStep s < s ∧ 2 < (TextII.sqrtStep s) ^ 2 := by
  have hp : 0 < TextII.sqrtStep s := by unfold TextII.sqrtStep; positivity
  have hd := TextII.sqrtStepDiff s hs
  have hn : (2 - s ^ 2) / (s + 2) < 0 := div_neg_of_neg_of_pos (by linarith) (by linarith)
  have he := TextII.sqrtStepSquare s hs
  have hpos : 0 < 2 * (s ^ 2 - 2) / (s + 2) ^ 2 := div_pos (by linarith) (by positivity)
  exact ⟨hp, by linarith, by linarith⟩

```



## 63. 発展：有理数には上限が存在しない

平方が2の有理数はないという既習の結果は hNoSquare として明示します。実数の存在や平方根は使用しません。

```lean

example (hNoSquare : ∀ s : ℚ, s ^ 2 ≠ 2) : ¬ ∃ s : ℚ, IsLUB TextII.sqrtCut s := by
  intro h
  rcases h with ⟨s, hs⟩
  have h1 : (1 : ℚ) ∈ TextII.sqrtCut := by change (1 : ℚ) ≤ 0 ∨ (1 : ℚ) ^ 2 < 2; norm_num
  have hle : (1 : ℚ) ≤ s := hs.1 h1
  have hp : 0 < s := by linarith
  by_cases hlt : s ^ 2 < 2
  have hm : TextII.sqrtStep s ∈ TextII.sqrtCut := Or.inr (TextII.sqrtStepBelow s hp hlt)
  exact (not_lt_of_ge (hs.1 hm)) (TextII.sqrtStepLarger s hp hlt)
  have hgt : 2 < s ^ 2 := lt_of_le_of_ne (le_of_not_gt hlt) (Ne.symm (hNoSquare s))
  rcases TextII.sqrtStepAbove s hp hgt with ⟨hp', hlt', hsq'⟩
  have hub : TextII.sqrtStep s ∈ upperBounds TextII.sqrtCut := TextII.sqrtCutUpper _ hp' hsq'
  exact (not_lt_of_ge (hs.2 hub)) hlt'

```



## 64. 自然数から自作整数への単射

自然数から自作整数への単射。定義と既習の定理を一つずつ使いましょう。

```lean

example : Function.Injective TextII.natToMyInt := by
  intro n m h
  have hr := TextII.intRelOfMkEq (n, 0) (m, 0) h
  change n + 0 = 0 + m at hr
  omega

```



## 65. 整数から自作有理数への単射

整数から自作有理数への単射。定義と既習の定理を一つずつ使いましょう。

```lean

example : Function.Injective TextII.intToMyRat := by
  intro a b h
  change TextII.mkRat (TextII.frac a 1 (by norm_num)) = TextII.mkRat (TextII.frac b 1 (by norm_num)) at h
  have hr : TextII.ratRel (TextII.frac a 1 (by norm_num)) (TextII.frac b 1 (by norm_num)) := Quotient.exact h
  change a * 1 = 1 * b at hr
  simp only [mul_one, one_mul] at hr
  exact hr

```



## 66. 有理数から自作実数への単射

有理数から自作実数への単射。定義と既習の定理を一つずつ使いましょう。

```lean

example : Function.Injective TextII.ratToMyReal := by
  intro q r h
  by_contra hne
  have hr : TextII.seqRel (TextII.constSeq q) (TextII.constSeq r) := Quotient.exact h
  exact TextII.constNotRel q r hne hr

```


