# 第19ワールド：可算集合

Math215 第II巻 第19章、本文213〜221ページ。演習19.8および任意演習19.9を収録。

可算は有限または可算無限。Leanでは0始まり。命題19.2は単射の合成、定理19.4は対角線による写像を構成し、定理19.7はライブラリの定理を使う。選択公理を回避した形式化ではない。

## 1. 可算性の定義
教科書の可算は高々可算の意味です。Lean の自然数は0始まりです。

```lean
example (α : Type*) : Countable α ↔ ∃ f : α → ℕ, Function.Injective f := by
  exact countable_iff_exists_injective α
```

## 2. 有限型も可算である
有限型も可算である。各段階で仮定とゴールの対応を確認しましょう。

```lean
example : Countable (Fin 3) := by
  apply (countable_iff_exists_injective (Fin 3)).mpr
  refine ⟨fun i : Fin 3 => i.val, ?_⟩
  intro a b hab
  apply Fin.ext
  exact hab
```

## 3. 命題19.2：単射による可算性
命題19.2：単射による可算性。各段階で仮定とゴールの対応を確認しましょう。

```lean
example {α β : Type*} [Countable β] (f : α → β) (hf : Function.Injective f) : Countable α := by
  rcases Countable.exists_injective_nat β with ⟨g, hg⟩
  apply (countable_iff_exists_injective α).mpr
  refine ⟨g ∘ f, ?_⟩
  exact TextII.compInjective f g hf hg
```

## 4. 可算集合の部分集合
可算集合の部分集合。各段階で仮定とゴールの対応を確認しましょう。

```lean
example {α : Type*} [Countable α] (S : Set α) : S.Countable := by
  change Countable ↥S
  exact TextII.countableOfInj (TextII.inclusion S) (TextII.inclusionInjective S)
```

## 5. 可算無限性の定義
可算無限性の定義。各段階で仮定とゴールの対応を確認しましょう。

```lean
example (α : Type*) : TextII.CountablyInfinite α ↔ Nonempty (ℕ ≃ α) := by
  rfl
```

## 6. 可算かつ無限なら可算無限
可算かつ無限なら可算無限。各段階で仮定とゴールの対応を確認しましょう。

```lean
example (α : Type*) [Countable α] [Infinite α] : TextII.CountablyInfinite α := by
  rcases Countable.exists_injective_nat α with ⟨f, hf⟩
  rcases TextII.schroederBernstein (Infinite.natEmbedding α) f (Infinite.natEmbedding α).injective hf with ⟨g, hg⟩
  exact ⟨Equiv.ofBijective g hg⟩
```

## 7. 可算無限なら可算
可算無限なら可算。各段階で仮定とゴールの対応を確認しましょう。

```lean
example (α : Type*) (h : TextII.CountablyInfinite α) : Countable α := by
  rcases h with ⟨e⟩
  exact Function.Injective.countable e.symm.injective
```

## 8. 教科書の可算性との整合性
教科書の可算性との整合性。各段階で仮定とゴールの対応を確認しましょう。

```lean
example (α : Type*) : Countable α ↔ Finite α ∨ TextII.CountablyInfinite α := by
  constructor
  intro hc
  letI : Countable α := hc
  rcases finite_or_infinite α with hf | hi
  left
  exact hf
  right
  letI : Infinite α := hi
  exact TextII.countablyInfiniteOfCountable α
  intro h
  rcases h with hf | hi
  letI : Finite α := hf
  infer_instance
  exact TextII.countablyInfiniteCountable α hi
```

## 9. 整数の番号は非負
整数の番号は非負。各段階で仮定とゴールの対応を確認しましょう。

```lean
example (z : ℤ) : 0 ≤ TextII.intRankZ z := by
  by_cases hz : 0 < z
  unfold TextII.intRankZ
  rw [if_pos hz]
  omega
  unfold TextII.intRankZ
  rw [if_neg hz]
  omega
```

## 10. 整数の番号付けの具体例
整数の番号付けの具体例。各段階で仮定とゴールの対応を確認しましょう。

```lean
example : TextII.intRank (-2) = 4 := by
  decide
```

## 11. 番号を整数に戻す
番号を整数に戻す。各段階で仮定とゴールの対応を確認しましょう。

```lean
example (z : ℤ) : (TextII.intRank z : ℤ) = TextII.intRankZ z := by
  change ((TextII.intRankZ z).toNat : ℤ) = TextII.intRankZ z
  exact Int.toNat_of_nonneg (TextII.intRankNonneg z)
```

## 12. 整数の番号付けは単射
整数の番号付けは単射。各段階で仮定とゴールの対応を確認しましょう。

```lean
example : Function.Injective TextII.intRankZ := by
  intro a b hab
  by_cases ha : 0 < a
  by_cases hb : 0 < b
  simp only [TextII.intRankZ, if_pos ha, if_pos hb] at hab
  omega
  simp only [TextII.intRankZ, if_pos ha, if_neg hb] at hab
  omega
  by_cases hb : 0 < b
  simp only [TextII.intRankZ, if_neg ha, if_pos hb] at hab
  omega
  simp only [TextII.intRankZ, if_neg ha, if_neg hb] at hab
  omega
```

## 13. 自然数への番号付けは単射
自然数への番号付けは単射。各段階で仮定とゴールの対応を確認しましょう。

```lean
example : Function.Injective TextII.intRank := by
  intro a b hab
  have h := congrArg (fun n : ℕ => (n : ℤ)) hab
  change (TextII.intRank a : ℤ) = (TextII.intRank b : ℤ) at h
  rw [TextII.intRankCast a, TextII.intRankCast b] at h
  exact TextII.intRankZInj h
```

## 14. 偶数番号の原像
偶数番号の原像。各段階で仮定とゴールの対応を確認しましょう。

```lean
example (k : ℕ) (hk : k % 2 = 0) : TextII.intRank (-((k / 2 : ℕ) : ℤ)) = k := by
  have hz : ¬ 0 < -((k / 2 : ℕ) : ℤ) := by omega
  have h := TextII.intRankCast (-((k / 2 : ℕ) : ℤ))
  rw [TextII.intRankZ, if_neg hz] at h
  omega
```

## 15. 奇数番号の原像
奇数番号の原像。各段階で仮定とゴールの対応を確認しましょう。

```lean
example (k : ℕ) (hk : k % 2 ≠ 0) : TextII.intRank (((k / 2 : ℕ) : ℤ) + 1) = k := by
  have hz : 0 < ((k / 2 : ℕ) : ℤ) + 1 := by omega
  have h := TextII.intRankCast (((k / 2 : ℕ) : ℤ) + 1)
  rw [TextII.intRankZ, if_pos hz] at h
  omega
```

## 16. 整数の番号付けは全射
整数の番号付けは全射。各段階で仮定とゴールの対応を確認しましょう。

```lean
example : Function.Surjective TextII.intRank := by
  intro k
  by_cases hk : k % 2 = 0
  exact ⟨-((k / 2 : ℕ) : ℤ), TextII.intRankEven k hk⟩
  exact ⟨((k / 2 : ℕ) : ℤ) + 1, TextII.intRankOdd k hk⟩
```

## 17. 命題19.3：整数は可算無限
命題19.3：整数は可算無限。各段階で仮定とゴールの対応を確認しましょう。

```lean
example : TextII.CountablyInfinite ℤ := by
  exact ⟨TextII.intEquiv.symm⟩
```

## 18. 三角数の計算
三角数の計算。各段階で仮定とゴールの対応を確認しましょう。

```lean
example : TextII.tri 4 = 10 := by
  rfl
```

## 19. 三角数の公式：帰納段階
三角数の公式：帰納段階。各段階で仮定とゴールの対応を確認しましょう。

```lean
example (n : ℕ) (ih : 2 * TextII.tri n = n * (n + 1)) : 2 * TextII.tri (n + 1) = (n + 1) * (n + 1 + 1) := by
  change 2 * (TextII.tri n + (n + 1)) = (n + 1) * (n + 1 + 1)
  have h : 2 * (TextII.tri n + (n + 1)) = 2 * TextII.tri n + 2 * (n + 1) := by ring
  rw [h, ih]
  ring
```

## 20. 三角数の公式：帰納法
三角数の公式：帰納法。各段階で仮定とゴールの対応を確認しましょう。

```lean
example (n : ℕ) : 2 * TextII.tri n = n * (n + 1) := by
  exact Nat.rec (motive := fun k => 2 * TextII.tri k = k * (k + 1)) rfl TextII.triTwiceStep n
```

## 21. 三角数の単調性
三角数の単調性。各段階で仮定とゴールの対応を確認しましょう。

```lean
example : Monotone TextII.tri := by
  apply monotone_nat_of_le_succ
  intro n
  change TextII.tri n ≤ TextII.tri n + (n + 1)
  omega
```

## 22. 対角線による番号付けの例
対角線による番号付けの例。各段階で仮定とゴールの対応を確認しましょう。

```lean
example : TextII.diagCode (1, 2) = 7 := by
  rfl
```

## 23. 異なる対角線の番号は重ならない
異なる対角線の番号は重ならない。各段階で仮定とゴールの対応を確認しましょう。

```lean
example (a b c d : ℕ) (h : a + b < c + d) : TextII.diagCode (a, b) < TextII.diagCode (c, d) := by
  have ht : TextII.tri (a + b + 1) ≤ TextII.tri (c + d) := TextII.triMono (by omega)
  change TextII.tri (a + b) + (a + b + 1) ≤ TextII.tri (c + d) at ht
  change TextII.tri (a + b) + a < TextII.tri (c + d) + c
  omega
```

## 24. 等しい番号なら同じ対角線
等しい番号なら同じ対角線。各段階で仮定とゴールの対応を確認しましょう。

```lean
example (a b c d : ℕ) (h : TextII.diagCode (a, b) = TextII.diagCode (c, d)) : a + b = c + d := by
  by_contra hn
  by_cases hl : a + b < c + d
  have ht := TextII.diagSeparated a b c d hl
  omega
  have hg : c + d < a + b := by omega
  have ht := TextII.diagSeparated c d a b hg
  omega
```

## 25. 対角線の番号付けは単射
対角線の番号付けは単射。各段階で仮定とゴールの対応を確認しましょう。

```lean
example : Function.Injective TextII.diagCode := by
  intro p q h
  rcases p with ⟨a, b⟩
  rcases q with ⟨c, d⟩
  have hs := TextII.diagSame a b c d h
  change TextII.tri (a + b) + a = TextII.tri (c + d) + c at h
  rw [hs] at h
  have ha : a = c := by omega
  have hb : b = d := by omega
  subst c
  subst d
  rfl
```

## 26. 全射性の準備：次の対角線へ
全射性の準備：次の対角線へ。各段階で仮定とゴールの対応を確認しましょう。

```lean
example (a k : ℕ) (h : TextII.diagCode (a, 0) = k) : TextII.diagCode (0, a + 1) = k + 1 := by
  change TextII.tri (a + 0) + a = k at h
  change TextII.tri (0 + (a + 1)) + 0 = k + 1
  simp only [Nat.add_zero, Nat.zero_add] at h ⊢
  change TextII.tri a + (a + 1) = k + 1
  omega
```

## 27. 全射性の準備：同じ対角線を進む
全射性の準備：同じ対角線を進む。各段階で仮定とゴールの対応を確認しましょう。

```lean
example (a b k : ℕ) (h : TextII.diagCode (a, b + 1) = k) : TextII.diagCode (a + 1, b) = k + 1 := by
  change TextII.tri (a + (b + 1)) + a = k at h
  change TextII.tri (a + 1 + b) + (a + 1) = k + 1
  have hs : a + 1 + b = a + (b + 1) := by omega
  rw [hs]
  omega
```

## 28. 全射性：帰納段階
全射性：帰納段階。各段階で仮定とゴールの対応を確認しましょう。

```lean
example (k : ℕ) (ih : ∃ p : ℕ × ℕ, TextII.diagCode p = k) : ∃ p : ℕ × ℕ, TextII.diagCode p = k + 1 := by
  rcases ih with ⟨⟨a, b⟩, h⟩
  rcases b with _ | b
  exact ⟨(0, a + 1), TextII.diagNextRow a k h⟩
  exact ⟨(a + 1, b), TextII.diagNextWithin a b k h⟩
```

## 29. 対角線の番号付けは全射
対角線の番号付けは全射。各段階で仮定とゴールの対応を確認しましょう。

```lean
example : Function.Surjective TextII.diagCode := by
  intro k
  exact Nat.rec (motive := fun n => ∃ p : ℕ × ℕ, TextII.diagCode p = n) ⟨(0, 0), rfl⟩ TextII.diagSurjStep k
```

## 30. 定理19.4：自然数の組は可算無限
定理19.4：自然数の組は可算無限。各段階で仮定とゴールの対応を確認しましょう。

```lean
example : TextII.CountablyInfinite (ℕ × ℕ) := by
  exact ⟨TextII.diagEquiv.symm⟩
```

## 31. 最初の番号に対応する値
最初の番号に対応する値。各段階で仮定とゴールの対応を確認しましょう。

```lean
example {α : Type*} (e : ℕ → α) (he : Function.Surjective e) (a : α) : e (TextII.firstIndex e he a) = a := by
  classical
  unfold TextII.firstIndex
  exact Nat.find_spec (he a)
```

## 32. 最初の番号の最小性
最初の番号の最小性。各段階で仮定とゴールの対応を確認しましょう。

```lean
example {α : Type*} (e : ℕ → α) (he : Function.Surjective e) (a : α) (n : ℕ) (hn : e n = a) : TextII.firstIndex e he a ≤ n := by
  classical
  unfold TextII.firstIndex
  exact Nat.find_min' (he a) hn
```

## 33. 最初の番号を取る写像は単射
最初の番号を取る写像は単射。各段階で仮定とゴールの対応を確認しましょう。

```lean
example {α : Type*} (e : ℕ → α) (he : Function.Surjective e) : Function.Injective (TextII.firstIndex e he) := by
  intro a b hab
  have h := congrArg e hab
  rw [TextII.firstIndexSpec e he a, TextII.firstIndexSpec e he b] at h
  exact h
```

## 34. 全射による列挙から可算性
全射による列挙から可算性。各段階で仮定とゴールの対応を確認しましょう。

```lean
example {α : Type*} (e : ℕ → α) (he : Function.Surjective e) : Countable α := by
  exact Function.Injective.countable (TextII.firstIndexInj e he)
```

## 35. 命題19.5：可算集合の像は可算
命題19.5：可算集合の像は可算。各段階で仮定とゴールの対応を確認しましょう。

```lean
example {α β : Type*} [Countable α] (f : α → β) : (Set.range f).Countable := by
  change Countable ↥(Set.range f)
  exact Function.Surjective.countable (TextII.toRangeSurjective f)
```

## 36. 非空集合の可算性と列挙
非空集合の可算性と列挙。各段階で仮定とゴールの対応を確認しましょう。

```lean
example (α : Type*) [Nonempty α] : Countable α ↔ ∃ e : ℕ → α, Function.Surjective e := by
  constructor
  intro hc
  letI : Countable α := hc
  exact exists_surjective_nat α
  intro h
  rcases h with ⟨e, he⟩
  exact TextII.countableFromEnumeration e he
```

## 37. 空集合には自然数からの写像がない
空集合には自然数からの写像がない。各段階で仮定とゴールの対応を確認しましょう。

```lean
example : ¬ Nonempty (ℕ → Fin 0) := by
  intro h
  rcases h with ⟨e⟩
  exact Fin.elim0 (e 0)
```

## 38. 正の自然数を正の有理数に変換する
正の自然数を正の有理数に変換する。各段階で仮定とゴールの対応を確認しましょう。

```lean
example (n : TextII.PosNat) : (0 : ℚ) < (n.val : ℚ) := by
  exact_mod_cast n.property
```

## 39. 正の有理数の分子は正
正の有理数の分子は正。各段階で仮定とゴールの対応を確認しましょう。

```lean
example (r : TextII.PosRat) : 0 < r.val.num := by
  have hd : (0 : ℚ) < (r.val.den : ℚ) := by exact_mod_cast r.val.den_pos
  by_contra hn
  have hnq : (r.val.num : ℚ) ≤ 0 := by exact_mod_cast (le_of_not_gt hn)
  have hbad : (r.val.num : ℚ) / (r.val.den : ℚ) ≤ 0 := div_nonpos_of_nonpos_of_nonneg hnq (le_of_lt hd)
  rw [Rat.num_div_den] at hbad
  exact (not_le_of_gt r.property) hbad
```

## 40. 正の有理数への分数写像は全射
正の有理数への分数写像は全射。各段階で仮定とゴールの対応を確認しましょう。

```lean
example : Function.Surjective TextII.posFraction := by
  intro r
  have hn := TextII.posRatNumPos r
  have hp : 0 < r.val.num.toNat := by omega
  refine ⟨(⟨r.val.num.toNat, hp⟩, ⟨r.val.den, r.val.den_pos⟩), ?_⟩
  apply Subtype.ext
  change (r.val.num.toNat : ℚ) / (r.val.den : ℚ) = r.val
  have hc : (r.val.num.toNat : ℤ) = r.val.num := Int.toNat_of_nonneg (le_of_lt hn)
  have hcq : (r.val.num.toNat : ℚ) = (r.val.num : ℚ) := by exact_mod_cast hc
  rw [hcq]
  exact Rat.num_div_den r.val
```

## 41. 正の有理数は可算
正の有理数は可算。各段階で仮定とゴールの対応を確認しましょう。

```lean
example : Countable TextII.PosRat := by
  exact Function.Surjective.countable TextII.posFractionSurj
```

## 42. 符号付き分数写像は全射
符号付き分数写像は全射。各段階で仮定とゴールの対応を確認しましょう。

```lean
example : Function.Surjective TextII.fraction := by
  intro r
  refine ⟨(r.num, ⟨r.den, r.den_pos⟩), ?_⟩
  exact Rat.num_div_den r
```

## 43. 有理数全体は可算
有理数全体は可算。各段階で仮定とゴールの対応を確認しましょう。

```lean
example : Countable ℚ := by
  exact Function.Surjective.countable TextII.fractionSurj
```

## 44. 自然数から有理数への単射
自然数から有理数への単射。各段階で仮定とゴールの対応を確認しましょう。

```lean
example : Function.Injective (fun n : ℕ => (n : ℚ)) := by
  intro a b h
  change (a : ℚ) = (b : ℚ) at h
  exact_mod_cast h
```

## 45. 定理19.6：有理数は可算無限
定理19.6：有理数は可算無限。各段階で仮定とゴールの対応を確認しましょう。

```lean
example : TextII.CountablyInfinite ℚ := by
  letI : Countable ℚ := TextII.rationalsCountable
  rcases Countable.exists_injective_nat ℚ with ⟨f, hf⟩
  rcases TextII.schroederBernstein (fun n : ℕ => (n : ℚ)) f TextII.natRatInj hf with ⟨g, hg⟩
  exact ⟨Equiv.ofBijective g hg⟩
```

## 46. 有理数の稠密性
有理数の稠密性。各段階で仮定とゴールの対応を確認しましょう。

```lean
example (a b : ℚ) (h : a < b) : ∃ c : ℚ, a < c ∧ c < b := by
  refine ⟨(a + b) / 2, ?_, ?_⟩
  linarith
  linarith
```

## 47. 定理19.7：可算個の可算集合の和
定理19.7：可算個の可算集合の和。各段階で仮定とゴールの対応を確認しましょう。

```lean
example {α ι : Type*} [Countable ι] (A : ι → Set α) (hA : ∀ i, (A i).Countable) : (⋃ i, A i).Countable := by
  exact Set.countable_iUnion hA
```

## 48. 依存する直積から和集合への全射
依存する直積から和集合への全射。各段階で仮定とゴールの対応を確認しましょう。

```lean
example {α : Type*} (A : ℕ → Set α) : Function.Surjective (TextII.unionMap A) := by
  intro x
  rcases Set.mem_iUnion.mp x.property with ⟨n, hn⟩
  refine ⟨⟨n, ⟨x.val, hn⟩⟩, ?_⟩
  apply Subtype.ext
  rfl
```

## 49. 演習19.8-A：三元集合との直積の単射
演習19.8-A：三元集合との直積の単射。各段階で仮定とゴールの対応を確認しましょう。

```lean
example : Function.Injective TextII.block3 := by
  intro p q h
  rcases p with ⟨a, r⟩
  rcases q with ⟨b, s⟩
  change 3 * a + r.val = 3 * b + s.val at h
  have hr : r.val < 3 := r.isLt
  have hs : s.val < 3 := s.isLt
  have hab : a = b := by omega
  have hrs : r.val = s.val := by omega
  have he : r = s := Fin.ext hrs
  subst b
  subst s
  rfl
```

## 50. 演習19.8-B：三元集合との直積の全射
演習19.8-B：三元集合との直積の全射。各段階で仮定とゴールの対応を確認しましょう。

```lean
example : Function.Surjective TextII.block3 := by
  intro m
  have hm : m % 3 < 3 := by omega
  refine ⟨(m / 3, ⟨m % 3, hm⟩), ?_⟩
  change 3 * (m / 3) + m % 3 = m
  omega
```

## 51. 演習19.8-C：可算無限性
演習19.8-C：可算無限性。各段階で仮定とゴールの対応を確認しましょう。

```lean
example : TextII.CountablyInfinite (ℕ × Fin 3) := by
  exact ⟨(Equiv.ofBijective TextII.block3 ⟨TextII.block3Inj, TextII.block3Surj⟩).symm⟩
```

## 52. 任意演習19.9-A：分母固定の集合は可算
任意演習19.9-A：分母固定の集合は可算。各段階で仮定とゴールの対応を確認しましょう。

```lean
example (q : TextII.PosNat) : (TextII.denominatorRow q).Countable := by
  unfold TextII.denominatorRow
  exact TextII.countableRange (fun p : ℤ => (p : ℚ) / (q.val : ℚ))
```

## 53. 任意演習19.9-B：すべての分母の和集合
任意演習19.9-B：すべての分母の和集合。各段階で仮定とゴールの対応を確認しましょう。

```lean
example : (⋃ q : TextII.PosNat, TextII.denominatorRow q) = Set.univ := by
  apply Set.ext
  intro r
  constructor
  intro hr
  exact Set.mem_univ r
  intro hr
  apply Set.mem_iUnion.mpr
  exact ⟨⟨r.den, r.den_pos⟩, ⟨r.num, Rat.num_div_den r⟩⟩
```

## 54. 任意演習19.9-C：可算和による有理数の可算性
任意演習19.9-C：可算和による有理数の可算性。各段階で仮定とゴールの対応を確認しましょう。

```lean
example : Countable ℚ := by
  have h := TextII.countableUnion TextII.denominatorRow TextII.denominatorRowCountable
  rw [TextII.denominatorUnion] at h
  exact Set.countable_univ_iff.mp h
```

## 55. 任意演習19.9-D：共通列挙規則の全射性
任意演習19.9-D：共通列挙規則の全射性。各段階で仮定とゴールの対応を確認しましょう。

```lean
example : Function.Surjective (fun p : TextII.PosNat × ℕ => TextII.commonEnumeration p.1 p.2) := by
  intro r
  refine ⟨(⟨r.den, r.den_pos⟩, TextII.intEquiv r.num), ?_⟩
  change (TextII.intEquiv.symm (TextII.intEquiv r.num) : ℚ) / (r.den : ℚ) = r
  rw [TextII.intEquiv.symm_apply_apply]
  exact Rat.num_div_den r
```

## 56. 総仕上げ：共通列挙規則から可算性
教科書の数学的議論では共通規則により可算選択を回避します。このLeanコード全体が選択公理に依存しないという意味ではありません。

```lean
example : Countable ℚ := by
  exact Function.Surjective.countable TextII.commonEnumerationSurj
```
