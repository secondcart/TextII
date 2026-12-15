# 第20ワールド：非可算集合

第33回・Math215 第II巻 第20章（本文222〜228ページ）に対応。

先頭と尾部への分解による証明は講座のLean版の方針に従います。級数の理論自体はMathlibの定理を利用します。

教科書は1始まり、Leanは0始まりです。二進級数では異なる列の値が一致し得ますが、三進級数では先頭0の値は[0,1/3]、先頭1の値は[2/3,1]に入ります。

補助教材は通常のLeanで確認してください。ゲーム内では帰納法の基底・帰納段階を分け、Nat.recを利用します。

## 1. 0–1無限列の成分

BitSeq は ℕ → Bool の別名です。自然数 n が列の位置、zeroSeq n がその成分です。

```lean

example (n : ℕ) : TextII.zeroSeq n = false := by
  rfl

```

## 2. 交互に現れる0と1

交互に現れる0と1。仮定とゴールの対応を一つずつ確認しましょう。

```lean

example : TextII.alternatingSeq 0 = false ∧ TextII.alternatingSeq 1 = true := by
  constructor
  decide
  decide

```

## 3. 0–1無限列全体は空でない

0–1無限列全体は空でない。仮定とゴールの対応を一つずつ確認しましょう。

```lean

example : Nonempty TextII.BitSeq := by
  exact ⟨TextII.zeroSeq⟩

```

## 4. 反転した値は元と異なる

反転した値は元と異なる。仮定とゴールの対応を一つずつ確認しましょう。

```lean

example (b : Bool) : (!b) ≠ b := by
  cases b <;> decide

```

## 5. 演習20.3：対角成分の反転

f n は第n番目の列全体、f n n はその第n成分です。列の番号と成分の番号を区別しましょう。

```lean

example (f : ℕ → TextII.BitSeq) (n : ℕ) : TextII.diagonal f n ≠ f n n := by
  change (!(f n n)) ≠ f n n
  exact TextII.flipNe (f n n)

```

## 6. 対角線で作った列は各列と異なる

対角線で作った列は各列と異なる。仮定とゴールの対応を一つずつ確認しましょう。

```lean

example (f : ℕ → TextII.BitSeq) (n : ℕ) : TextII.diagonal f ≠ f n := by
  intro h
  have hn : TextII.diagonal f n = f n n := congrArg (fun s : TextII.BitSeq => s n) h
  exact TextII.exercise20_3 f n hn

```

## 7. どの列挙も全射ではない

どの列挙も全射ではない。仮定とゴールの対応を一つずつ確認しましょう。

```lean

example (f : ℕ → TextII.BitSeq) : ¬ Function.Surjective f := by
  intro hf
  rcases hf (TextII.diagonal f) with ⟨n, hn⟩
  exact TextII.diagonalNe f n hn.symm

```

## 8. 定理20.1：0–1無限列全体は非可算

定理20.1：0–1無限列全体は非可算。仮定とゴールの対応を一つずつ確認しましょう。

```lean

example : ¬ Countable TextII.BitSeq := by
  intro hc
  letI : Nonempty TextII.BitSeq := TextII.bitsNonempty
  rcases (TextII.countableIffEnumeration TextII.BitSeq).mp hc with ⟨f, hf⟩
  exact TextII.noSurjBitSeq f hf

```

## 9. 非可算性は単射の終域に伝わる

非可算性は単射の終域に伝わる。仮定とゴールの対応を一つずつ確認しましょう。

```lean

example {α β : Type*} (f : α → β) (hf : Function.Injective f) (ha : ¬ Countable α) : ¬ Countable β := by
  intro hb
  letI : Countable β := hb
  exact ha (TextII.countableOfInj f hf)

```

## 10. 実数に変換した桁の範囲

ここからは解析学の先取りです。二進級数には 0.1000… と 0.0111… の一致があるため、三進級数の桁0と2を使います。

```lean

example (b : Bool) : 0 ≤ TextII.digit b ∧ TextII.digit b ≤ 1 := by
  cases b <;> norm_num [TextII.digit]

```

## 11. 幾何級数の収束

Summable は級数が総和可能であることを表します。無限和の記号を書くだけでは、収束は保証されません。

```lean

example : Summable (fun n : ℕ => (1 / 3 : ℝ)^n) := by
  exact summable_geometric_of_lt_one (by norm_num) (by norm_num)

```

## 12. 重みの級数も収束する

重みの級数も収束する。仮定とゴールの対応を一つずつ確認しましょう。

```lean

example : Summable TextII.weight := by
  exact Summable.mul_left (2 / 3 : ℝ) TextII.geoSummable

```

## 13. 重みの非負性

重みの非負性。仮定とゴールの対応を一つずつ確認しましょう。

```lean

example (n : ℕ) : 0 ≤ TextII.weight n := by
  unfold TextII.weight
  positivity

```

## 14. 三進級数の各項は非負

三進級数の各項は非負。仮定とゴールの対応を一つずつ確認しましょう。

```lean

example (s : TextII.BitSeq) (n : ℕ) : 0 ≤ TextII.bitTerm s n := by
  exact mul_nonneg (TextII.weightNonneg n) (TextII.digitBounds (s n)).1

```

## 15. 三進級数の各項は重み以下

三進級数の各項は重み以下。仮定とゴールの対応を一つずつ確認しましょう。

```lean

example (s : TextII.BitSeq) (n : ℕ) : TextII.bitTerm s n ≤ TextII.weight n := by
  have h := mul_le_mul_of_nonneg_left (TextII.digitBounds (s n)).2 (TextII.weightNonneg n)
  rw [mul_one] at h
  exact h

```

## 16. 比較判定法で三進級数の収束を示す

比較判定法で三進級数の収束を示す。仮定とゴールの対応を一つずつ確認しましょう。

```lean

example (s : TextII.BitSeq) : Summable (TextII.bitTerm s) := by
  exact Summable.of_nonneg_of_le (TextII.termNonneg s) (TextII.termLe s) TextII.weightSummable

```

## 17. 重みの無限和は1

重みの無限和は1。仮定とゴールの対応を一つずつ確認しましょう。

```lean

example : (∑' n : ℕ, TextII.weight n) = 1 := by
  change (∑' n : ℕ, (2 / 3 : ℝ) * (1 / 3 : ℝ)^n) = 1
  rw [Summable.tsum_mul_left (2 / 3 : ℝ) TextII.geoSummable]
  rw [tsum_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 3) (by norm_num : (1 / 3 : ℝ) < 1)]
  norm_num

```

## 18. 三進級数の値は0以上1以下

三進級数の値は0以上1以下。仮定とゴールの対応を一つずつ確認しましょう。

```lean

example (s : TextII.BitSeq) : 0 ≤ TextII.ternary s ∧ TextII.ternary s ≤ 1 := by
  constructor
  exact tsum_nonneg (TextII.termNonneg s)
  have h := Summable.tsum_le_tsum (TextII.termLe s) (TextII.termSummable s) TextII.weightSummable
  rw [TextII.weightSum] at h
  exact h

```

## 19. 尾部の第n成分

尾部の第n成分。仮定とゴールの対応を一つずつ確認しましょう。

```lean

example (s : TextII.BitSeq) (n : ℕ) : TextII.tailSeq s n = s (n + 1) := by
  rfl

```

## 20. 添字を一つずらした項

添字を一つずらした項。仮定とゴールの対応を一つずつ確認しましょう。

```lean

example (s : TextII.BitSeq) (n : ℕ) : TextII.bitTerm s (n + 1) = (1 / 3 : ℝ) * TextII.bitTerm (TextII.tailSeq s) n := by
  simp only [TextII.bitTerm, TextII.weight, TextII.tailSeq, pow_succ]
  ring

```

## 21. 尾部の級数の和

尾部の級数の和。仮定とゴールの対応を一つずつ確認しましょう。

```lean

example (s : TextII.BitSeq) : (∑' n : ℕ, TextII.bitTerm s (n + 1)) = (1 / 3 : ℝ) * TextII.ternary (TextII.tailSeq s) := by
  rw [tsum_congr (TextII.termShift s)]
  exact Summable.tsum_mul_left (1 / 3 : ℝ) (TextII.termSummable (TextII.tailSeq s))

```

## 22. 三進級数を先頭と尾部に分解する

三進級数を先頭と尾部に分解する。仮定とゴールの対応を一つずつ確認しましょう。

```lean

example (s : TextII.BitSeq) : TextII.ternary s = (2 / 3 : ℝ) * TextII.digit (s 0) + (1 / 3 : ℝ) * TextII.ternary (TextII.tailSeq s) := by
  change (∑' n : ℕ, TextII.bitTerm s n) = _
  rw [Summable.tsum_eq_zero_add (TextII.termSummable s)]
  rw [TextII.tailSum s]
  simp [TextII.bitTerm, TextII.weight]

```

## 23. 先頭が0なら値は1/3以下

先頭が0なら値は1/3以下。仮定とゴールの対応を一つずつ確認しましょう。

```lean

example (s : TextII.BitSeq) (h : s 0 = false) : TextII.ternary s ≤ 1 / 3 := by
  have hb := (TextII.ternaryBounds (TextII.tailSeq s)).2
  rw [TextII.headTail s, h]
  change (2 / 3 : ℝ) * 0 + (1 / 3 : ℝ) * TextII.ternary (TextII.tailSeq s) ≤ 1 / 3
  linarith

```

## 24. 先頭が1なら値は2/3以上

先頭が1なら値は2/3以上。仮定とゴールの対応を一つずつ確認しましょう。

```lean

example (s : TextII.BitSeq) (h : s 0 = true) : 2 / 3 ≤ TextII.ternary s := by
  have hb := (TextII.ternaryBounds (TextII.tailSeq s)).1
  rw [TextII.headTail s, h]
  change (2 / 3 : ℝ) ≤ (2 / 3 : ℝ) * 1 + (1 / 3 : ℝ) * TextII.ternary (TextII.tailSeq s)
  linarith

```

## 25. 異なる先頭なら三進級数の値も異なる

異なる先頭なら三進級数の値も異なる。仮定とゴールの対応を一つずつ確認しましょう。

```lean

example (a b : TextII.BitSeq) (ha : a 0 = false) (hb : b 0 = true) : TextII.ternary a ≠ TextII.ternary b := by
  intro h
  have h₁ := TextII.headZeroUpper a ha
  have h₂ := TextII.headOneLower b hb
  linarith

```

## 26. 値が等しければ先頭が等しい

値が等しければ先頭が等しい。仮定とゴールの対応を一つずつ確認しましょう。

```lean

example (a b : TextII.BitSeq) (h : TextII.ternary a = TextII.ternary b) : a 0 = b 0 := by
  cases ha : a 0 <;> cases hb : b 0
  rfl
  exact False.elim (TextII.headMixed a b ha hb h)
  exact False.elim (TextII.headMixed b a hb ha h.symm)
  rfl

```

## 27. 値の一致は尾部でも維持される

値の一致は尾部でも維持される。仮定とゴールの対応を一つずつ確認しましょう。

```lean

example (a b : TextII.BitSeq) (h : TextII.ternary a = TextII.ternary b) : TextII.ternary (TextII.tailSeq a) = TextII.ternary (TextII.tailSeq b) := by
  have hh := TextII.headEq a b h
  rw [TextII.headTail a, TextII.headTail b, hh] at h
  linarith

```

## 28. 成分一致の帰納段階

成分一致の帰納段階。仮定とゴールの対応を一つずつ確認しましょう。

```lean

example (n : ℕ) (ih : ∀ a b : TextII.BitSeq, TextII.ternary a = TextII.ternary b → a n = b n) : ∀ a b : TextII.BitSeq, TextII.ternary a = TextII.ternary b → a (n + 1) = b (n + 1) := by
  intro a b h
  have ht := TextII.tailEq a b h
  exact ih (TextII.tailSeq a) (TextII.tailSeq b) ht

```

## 29. 数学的帰納法で全成分の一致を得る

数学的帰納法で全成分の一致を得る。仮定とゴールの対応を一つずつ確認しましょう。

```lean

example (n : ℕ) : ∀ a b : TextII.BitSeq, TextII.ternary a = TextII.ternary b → a n = b n := by
  exact Nat.rec (motive := fun k => ∀ a b : TextII.BitSeq, TextII.ternary a = TextII.ternary b → a k = b k) TextII.headEq TextII.digitEqStep n

```

## 30. 三進級数による写像は単射

三進級数による写像は単射。仮定とゴールの対応を一つずつ確認しましょう。

```lean

example : Function.Injective TextII.ternary := by
  intro a b h
  funext n
  exact TextII.digitEq n a b h

```

## 31. 定理20.2：実数は非可算

定理20.2：実数は非可算。仮定とゴールの対応を一つずつ確認しましょう。

```lean

example : ¬ Countable ℝ := by
  exact TextII.notCountableOfInj TextII.ternary TextII.ternaryInj TextII.bitSeqNotCountable

```

## 32. 閉区間への写像も単射

閉区間への写像も単射。仮定とゴールの対応を一つずつ確認しましょう。

```lean

example : Function.Injective TextII.ternaryInterval := by
  intro a b h
  have heq : TextII.ternary a = TextII.ternary b := congrArg (fun x : ↥(Set.Icc (0 : ℝ) 1) => x.val) h
  exact TextII.ternaryInj heq

```

## 33. 閉区間 [0,1] は非可算

閉区間 [0,1] は非可算。仮定とゴールの対応を一つずつ確認しましょう。

```lean

example : ¬ (Set.Icc (0 : ℝ) 1).Countable := by
  exact TextII.notCountableOfInj TextII.ternaryInterval TextII.intervalInj TextII.bitSeqNotCountable

```

## 34. 自然数から実数への単射

自然数から実数への単射。仮定とゴールの対応を一つずつ確認しましょう。

```lean

example : Function.Injective (fun n : ℕ => (n : ℝ)) := by
  intro a b h
  change (a : ℝ) = (b : ℝ) at h
  exact_mod_cast h

```

## 35. 自然数の濃度は実数の濃度より真に小さい

自然数の濃度は実数の濃度より真に小さい。仮定とゴールの対応を一つずつ確認しましょう。

```lean

example : TextII.SizeLT ℕ ℝ := by
  constructor
  exact TextII.sizeLEOfInj (fun n : ℕ => (n : ℝ)) TextII.natRealInj
  intro h
  rcases h with ⟨e⟩
  exact TextII.realsNotCountable (TextII.countableOfInj e.symm e.symm.injective)

```

## 36. 実数内の有理数全体は可算

実数内の有理数全体は可算。仮定とゴールの対応を一つずつ確認しましょう。

```lean

example : TextII.rationalReals.Countable := by
  letI : Countable ℚ := TextII.rationalsCountable
  exact TextII.countableRange (fun q : ℚ => (q : ℝ))

```

## 37. 演習20.4-A：有理数と無理数の和は全実数

演習20.4-A：有理数と無理数の和は全実数。仮定とゴールの対応を一つずつ確認しましょう。

```lean

example : TextII.rationalReals ∪ TextII.irrationalReals = Set.univ := by
  apply Set.ext
  intro x
  change (x ∈ TextII.rationalReals ∨ (True ∧ x ∉ TextII.rationalReals)) ↔ True
  by_cases h : x ∈ TextII.rationalReals
  simp [h]
  simp [h]

```

## 38. 演習20.4-B：無理数は非可算

任意演習です。一般の可算和では選択原理が関係しますが、今回は二つの可算集合の和だけを使います。

```lean

example : ¬ TextII.irrationalReals.Countable := by
  intro h
  have hu := Set.Countable.union TextII.rationalRealsCountable h
  rw [TextII.rationalIrrationalUnion] at hu
  exact TextII.realsNotCountable (Set.countable_univ_iff.mp hu)

```

## 39. 1の位置を部分集合にする

1の位置を部分集合にする。仮定とゴールの対応を一つずつ確認しましょう。

```lean

example (s : TextII.BitSeq) (n : ℕ) : n ∈ TextII.bitsToSet s ↔ s n = true := by
  rfl

```

## 40. 列を集合に変換して復元する

列を集合に変換して復元する。仮定とゴールの対応を一つずつ確認しましょう。

```lean

example (s : TextII.BitSeq) : TextII.setToBits (TextII.bitsToSet s) = s := by
  funext n
  cases h : s n <;> simp [TextII.setToBits, TextII.bitsToSet, h]

```

## 41. 集合を列に変換して復元する

集合を列に変換して復元する。仮定とゴールの対応を一つずつ確認しましょう。

```lean

example (S : Set ℕ) : TextII.bitsToSet (TextII.setToBits S) = S := by
  apply Set.ext
  intro n
  simp [TextII.bitsToSet, TextII.setToBits]

```

## 42. 0–1無限列と冪集合の濃度は等しい

0–1無限列と冪集合の濃度は等しい。仮定とゴールの対応を一つずつ確認しましょう。

```lean

example : TextII.SameSize TextII.BitSeq (Set ℕ) := by
  exact ⟨TextII.bitsSetEquiv⟩

```

## 43. 対角線論法を集合の言葉で表す

対角線論法を集合の言葉で表す。仮定とゴールの対応を一つずつ確認しましょう。

```lean

example (f : ℕ → TextII.BitSeq) : TextII.bitsToSet (TextII.diagonal f) = {n | n ∉ TextII.bitsToSet (f n)} := by
  apply Set.ext
  intro n
  change (!(f n n)) = true ↔ ¬ f n n = true
  cases f n n <;> decide

```

## 44. 総仕上げ：自然数の冪集合は非可算

総仕上げ：自然数の冪集合は非可算。仮定とゴールの対応を一つずつ確認しましょう。

```lean

example : ¬ Countable (Set ℕ) := by
  exact TextII.notCountableOfInj TextII.bitsSetEquiv TextII.bitsSetEquiv.injective TextII.bitSeqNotCountable

```

## 補足
三進級数の係数を2から1へ変えた写像は ternary の1/2倍であり、単射性を保ちます。数学的証明では最初に異なる成分を用います。Leanでは先頭と尾部の分解を用います。
