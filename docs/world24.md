# 第24ワールド：選択公理

第37回・Math215 第II巻 第24章（本文246〜251ページ、演習24.3の全4問、命題24.4）に対応。

## 学習方針

各集合が非空であることと、選択を一つの関数にまとめられることを区別します。明示的な規則、有限選択の帰納法、一般の選択の三つを比較します。Classical.choice は非空型から元を選び、Classical.choose は存在命題から証人を選び、Classical.choose_spec はその証人の性質を与えます。noncomputable は一般に計算によって値を得られない定義に用います。空集合を含む族と空の族は異なります。

有限個の選択を有限回の存在命題の分解で証明します。全ての有限段階で選択関数が存在することだけでは、無限の選択関数の存在は得られません。ZF の無矛盾性を仮定した選択公理の独立性は紹介のみで、その証明は扱いません。

HasLeastMembers は最小元の存在条件だけを表し、整列順序の全順序条件は別です。整列定理は通常の大小関係が整列順序だという意味ではありません。演習24.3(4)の数学的証明では、和集合に整列順序を入れ、各非空集合の一意な最小元への対応のグラフを分出で作ります。今回の Lean では Classical.choose を使うので、ZF 上の含意を公理依存性まで忠実に再現したわけではありません。

極大元と最大元は異なります。Zorn の補題は極大元を保証します。空の鎖の上界も示します。発展問題の ProperIdeal は環論を先取りする独自の条件であり、Mathlib 標準の Ideal そのものではありません。鎖の比較可能性が必要なのは加法の閉性です。

演習24.3(1)：集合族の小さい元 n を選ぶ。添字の一意性を確認する。 (2)：整数全体、および閉区間の正の元の集合に最小元がないことを示す。 (3)：空の鎖には空集合、非空の鎖には有限性から得た極大元を選ぶ。 (4)：上記の一意な最小元のグラフによる構成。

## 確認テスト（講座の10問）

1. 選択関数の条件は何か。
2. 族に空集合が含まれる場合は選択関数が存在するか。
3. 有限選択はどう証明するか。
4. Classical.choose_spec が与えるのは何か。
5. 整列順序の条件は何か。
6. 閉区間の通常順序が整列順序でないことを示す部分集合は何か。
7. Zorn の補題が保証するものは何か。
8. 選択公理と ZF 上同値な原理は何か。
9. 自然数の非空部分集合から最小元を選ぶとき ZF 上で選択公理が必要か。
10. 鎖の比較可能性を使うイデアルの条件は何か。

解答：1. 各集合に属する元を返す。2. 存在しない。3. 数学的帰納法。4. 選んだ証人の性質。5. 全順序かつ全ての非空部分集合に最小元がある。6. (0,1]。7. 極大元。8. 整列定理と Zorn の補題。9. 不要。10. 加法の閉性。

## 1. 選択関数の条件

集合族 A は添字 i に集合 A i を対応させます。選択関数は各集合に属する元を一つ返します。

```lean
example {ι α : Type*} (A : ι → Set α) (c : ι → α) (hc : TextII.IsChoiceFunction A c) (i : ι) : c i ∈ A i := by
  exact hc i
```

選択関数の条件を証明できました。

## 2. 有限集合族から具体的に選ぶ

講座の簡略例に従い、二つの集合から具体的に1と3を選びます。一般の選択原理は必要ありません。

```lean
example : TextII.IsChoiceFunction TextII.sampleChoiceFamily TextII.sampleChoiceValue := by
  intro i
  cases i
  simp [TextII.sampleChoiceFamily, TextII.sampleChoiceValue]
  simp [TextII.sampleChoiceFamily, TextII.sampleChoiceValue]
```

有限集合族から具体的に選ぶを証明できました。

## 3. 空集合を含む族には選択関数がない

空集合を含む族には選択関数がない。仮定と証明目標を確認しましょう。

```lean
example {ι α : Type*} (A : ι → Set α) (i : ι) (h : A i = ∅) : ¬ ∃ c : ι → α, TextII.IsChoiceFunction A c := by
  intro he
  rcases he with ⟨c, hc⟩
  have hi : c i ∈ A i := hc i
  rw [h] at hi
  exact hi
```

空集合を含む族には選択関数がないを証明できました。

## 4. 空の添字集合なら選択関数は存在する

空集合が族の中にある場合と、族自体が空の場合は異なります。後者では選択する添字が一つもありません。

```lean
example {α : Type*} (A : Empty → Set α) : ∃ c : Empty → α, TextII.IsChoiceFunction A c := by
  refine ⟨fun i => Empty.elim i, ?_⟩
  intro i
  exact Empty.elim i
```

空の添字集合なら選択関数は存在するを証明できました。

## 5. 一般の選択：選んだ元が条件を満たす

chooseFrom は Classical.choose によって存在命題から元を選ぶ非計算的な定義です。choose_spec はその性質の証明を返します。

```lean
example {ι α : Type*} (A : ι → Set α) (h : ∀ i, (A i).Nonempty) : TextII.IsChoiceFunction A (TextII.chooseFrom A h) := by
  intro i
  exact Classical.choose_spec (h i)
```

一般の選択：選んだ元が条件を満たすを証明できました。

## 6. 一般の選択関数の存在

一般の選択関数の存在。仮定と証明目標を確認しましょう。

```lean
example {ι α : Type*} (A : ι → Set α) (h : ∀ i, (A i).Nonempty) : ∃ c : ι → α, TextII.IsChoiceFunction A c := by
  refine ⟨TextII.chooseFrom A h, ?_⟩
  exact TextII.chooseFromValid A h
```

一般の選択関数の存在を証明できました。

## 7. 選んだ元は集合族の和集合に属する

選んだ元は集合族の和集合に属する。仮定と証明目標を確認しましょう。

```lean
example {ι α : Type*} (A : ι → Set α) (c : ι → α) (hc : TextII.IsChoiceFunction A c) (i : ι) : c i ∈ ⋃ j, A j := by
  apply Set.mem_iUnion.mpr
  exact ⟨i, hc i⟩
```

選んだ元は集合族の和集合に属するを証明できました。

## 8. 終域を和集合に変更する

終域を和集合に変更する。仮定と証明目標を確認しましょう。

```lean
example {ι α : Type*} (A : ι → Set α) (c : ι → α) (hc : TextII.IsChoiceFunction A c) (i : ι) : (TextII.intoChoiceUnion A c hc i).val ∈ A i := by
  change c i ∈ A i
  exact hc i
```

終域を和集合に変更するを証明できました。

## 9. 有限選択：帰納法の基底段階

有限選択：帰納法の基底段階。仮定と証明目標を確認しましょう。

```lean
example {α : Type*} : ∀ A : Fin 0 → Set α, (∀ i, (A i).Nonempty) → ∃ c : Fin 0 → α, TextII.IsChoiceFunction A c := by
  intro A hA
  refine ⟨Fin.elim0, ?_⟩
  intro i
  exact Fin.elim0 i
```

有限選択：帰納法の基底段階を証明できました。

## 10. 有限選択：先頭と残りを組み合わせる

Fin.cases x c は0で x、j.succ で c j を返す写像です。添字に依存する証明目標も Fin.cases で場合分けできます。

```lean
example {α : Type*} (n : ℕ) (A : Fin (n + 1) → Set α) (x : α) (c : Fin n → α) (hx : x ∈ A 0) (hc : TextII.IsChoiceFunction (fun i => A i.succ) c) : TextII.IsChoiceFunction A (Fin.cases x c) := by
  intro i
  refine Fin.cases (motive := fun k => Fin.cases x c k ∈ A k) ?_ ?_ i
  rw [Fin.cases_zero]
  exact hx
  intro j
  rw [Fin.cases_succ]
  exact hc j
```

有限選択：先頭と残りを組み合わせるを証明できました。

## 11. 有限選択：帰納段階

有限選択：帰納段階。仮定と証明目標を確認しましょう。

```lean
example {α : Type*} (n : ℕ) (ih : ∀ A : Fin n → Set α, (∀ i, (A i).Nonempty) → ∃ c : Fin n → α, TextII.IsChoiceFunction A c) : ∀ A : Fin (n + 1) → Set α, (∀ i, (A i).Nonempty) → ∃ c : Fin (n + 1) → α, TextII.IsChoiceFunction A c := by
  intro A hA
  rcases hA 0 with ⟨x, hx⟩
  rcases ih (fun i => A i.succ) (fun i => hA i.succ) with ⟨c, hc⟩
  refine ⟨Fin.cases x c, ?_⟩
  exact TextII.choiceConsValid n A x c hx hc
```

有限選択：帰納段階を証明できました。

## 12. 有限個の選択関数の存在：数学的帰納法

各有限段階の存在を帰納法で証明します。Classical.choose を使わず、存在命題から有限回証人を取り出す構成です。全ての有限段階に選択関数があるだけでは、無限全体の一つの選択関数は保証されません。

```lean
example {α : Type*} (n : ℕ) : ∀ A : Fin n → Set α, (∀ i, (A i).Nonempty) → ∃ c : Fin n → α, TextII.IsChoiceFunction A c := by
  exact Nat.rec (motive := fun k => ∀ A : Fin k → Set α, (∀ i, (A i).Nonempty) → ∃ c : Fin k → α, TextII.IsChoiceFunction A c) TextII.finiteChoiceZero TextII.finiteChoiceStep n
```

有限個の選択関数の存在：数学的帰納法を証明できました。

## 13. 自然数の非空部分集合には最小元がある

HasLeastMembers は最小元の存在だけを表します。整列順序には全順序も必要です。自然数の通常の順序は全順序であり、この条件も満たします。Lean の classical の依存性と ZF 上の証明可能性は区別します。

```lean
example : TextII.HasLeastMembers (fun a b : ℕ => a ≤ b) := by
  classical
  intro S hS
  refine ⟨Nat.find hS, Nat.find_spec hS, ?_⟩
  intro x hx
  exact Nat.find_min' hS hx
```

自然数の非空部分集合には最小元があるを証明できました。

## 14. 明示的な選択：閉区間の中点

明示的な選択：閉区間の中点。仮定と証明目標を確認しましょう。

```lean
example (a b : ℝ) (h : a ≤ b) : (a + b) / 2 ∈ Set.Icc a b := by
  change a ≤ (a + b) / 2 ∧ (a + b) / 2 ≤ b
  constructor
  linarith
  linarith
```

明示的な選択：閉区間の中点を証明できました。

## 15. 一般の選択を可算族に特殊化する

可算選択は一般の選択の特殊な場合です。第19ワールドで可算個の可算集合の和を扱ったときには、列挙写像を同時に選ぶ必要がありました。

```lean
example {α : Type*} (A : ℕ → Set α) (hA : ∀ n, (A n).Nonempty) : ∃ c : ℕ → α, TextII.IsChoiceFunction A c := by
  exact TextII.choiceExists A hA
```

一般の選択を可算族に特殊化するを証明できました。

## 16. 演習24.3(1)-A：隣接する自然数から小さい方を選ぶ

A_n は n と n+1 からなる集合です。明示的に n を選ぶので一般の選択原理は不要です。

```lean
example : TextII.IsChoiceFunction TextII.adjacentFamily (fun n => n) := by
  intro n
  change n ∈ ({n, n + 1} : Set ℕ)
  exact Set.mem_insert_iff.mpr (Or.inl rfl)
```

演習24.3(1)-A：隣接する自然数から小さい方を選ぶを証明できました。

## 17. 演習24.3(1)-B：集合から添字が一意に決まる

演習24.3(1)-B：集合から添字が一意に決まる。仮定と証明目標を確認しましょう。

```lean
example : Function.Injective TextII.adjacentFamily := by
  intro n m h
  have hn : n ∈ TextII.adjacentFamily n := TextII.adjacentChoice n
  have hm : m ∈ TextII.adjacentFamily m := TextII.adjacentChoice m
  rw [h] at hn
  rw [← h] at hm
  change n ∈ ({m, m + 1} : Set ℕ) at hn
  change m ∈ ({n, n + 1} : Set ℕ) at hm
  rw [Set.mem_insert_iff, Set.mem_singleton_iff] at hn
  rw [Set.mem_insert_iff, Set.mem_singleton_iff] at hm
  omega
```

同じ集合に対して異なる添字を割り当てることはありません。集合そのものを入力としても、小さい方を選ぶ規則は矛盾なく定まります。

## 18. 演習24.3(2)-A：整数の通常の順序は整列順序でない

演習24.3(2)-A：整数の通常の順序は整列順序でない。仮定と証明目標を確認しましょう。

```lean
example : ¬ TextII.HasLeastMembers (fun a b : ℤ => a ≤ b) := by
  intro hw
  rcases hw (Set.univ : Set ℤ) ⟨0, Set.mem_univ 0⟩ with ⟨m, hm, hmin⟩
  have hle : m ≤ m - 1 := hmin (m - 1) (Set.mem_univ (m - 1))
  omega
```

演習24.3(2)-A：整数の通常の順序は整列順序でないを証明できました。

## 19. 最小元の候補を半分にする

最小元の候補を半分にする。仮定と証明目標を確認しましょう。

```lean
example (m : ℝ) (hm : m ∈ Set.Ioc (0 : ℝ) 1) : m / 2 ∈ Set.Ioc (0 : ℝ) 1 := by
  change 0 < m ∧ m ≤ 1 at hm
  change 0 < m / 2 ∧ m / 2 ≤ 1
  constructor
  linarith [hm.1]
  linarith [hm.2]
```

最小元の候補を半分にするを証明できました。

## 20. 演習24.3(2)-B：半開区間には最小元がない

演習24.3(2)-B：半開区間には最小元がない。仮定と証明目標を確認しましょう。

```lean
example : ¬ ∃ m ∈ Set.Ioc (0 : ℝ) 1, ∀ x ∈ Set.Ioc (0 : ℝ) 1, m ≤ x := by
  intro he
  rcases he with ⟨m, hm, hmin⟩
  have hhalf : m / 2 ∈ Set.Ioc (0 : ℝ) 1 := TextII.positiveHalfMem m hm
  have hle : m ≤ m / 2 := hmin (m / 2) hhalf
  change 0 < m ∧ m ≤ 1 at hm
  linarith [hm.1]
```

演習24.3(2)-B：半開区間には最小元がないを証明できました。

## 21. 閉区間の中で正の元を半分にする

閉区間の中で正の元を半分にする。仮定と証明目標を確認しましょう。

```lean
example (m : TextII.ClosedInterval) (hm : 0 < m.val) : m.val / 2 ∈ Set.Icc (0 : ℝ) 1 := by
  have hbound : (0 : ℝ) ≤ m.val ∧ m.val ≤ 1 := m.property
  change 0 ≤ m.val / 2 ∧ m.val / 2 ≤ 1
  constructor
  linarith [hm]
  linarith [hbound.2]
```

閉区間の中で正の元を半分にするを証明できました。

## 22. 演習24.3(2)-C：閉区間の通常の順序は整列順序でない

第18ワールドの ClosedInterval を再利用します。閉区間全体の最小元0の存在だけでは整列順序とはいえません。

```lean
example : ¬ TextII.HasLeastMembers (fun a b : TextII.ClosedInterval => a.val ≤ b.val) := by
  intro hw
  have h1 : (1 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have hne : ({x : TextII.ClosedInterval | 0 < x.val} : Set TextII.ClosedInterval).Nonempty := ⟨⟨1, h1⟩, (show (0 : ℝ) < 1 from by norm_num)⟩
  rcases hw _ hne with ⟨m, hm, hmin⟩
  change 0 < m.val at hm
  have hhalf : m.val / 2 ∈ Set.Icc (0 : ℝ) 1 := TextII.unitIntervalHalfMem m hm
  have hpos : (0 : ℝ) < m.val / 2 := by linarith
  have hle : m.val ≤ m.val / 2 := hmin ⟨m.val / 2, hhalf⟩ hpos
  linarith
```

演習24.3(2)-C：閉区間の通常の順序は整列順序でないを証明できました。

## 23. 三元集合の真部分集合に空集合が含まれる

三元集合の真部分集合に空集合が含まれる。仮定と証明目標を確認しましょう。

```lean
example : (∅ : Set (Fin 3)) ∈ TextII.properThree := by
  change (∅ : Set (Fin 3)) ≠ Set.univ
  intro h
  have hx : (0 : Fin 3) ∈ (Set.univ : Set (Fin 3)) := Set.mem_univ 0
  rw [← h] at hx
  exact hx
```

三元集合の真部分集合に空集合が含まれるを証明できました。

## 24. 鎖の二つの元は比較可能

Mathlib の IsChain は異なる元の比較可能性を表します。反射的な関係 ≤ については total で同じ元の場合も含めた比較可能性が得られます。

```lean
example (C : Set (Set (Fin 3))) (hC : IsChain (fun X Y : Set (Fin 3) => X ≤ Y) C) (X Y : Set (Fin 3)) (hX : X ∈ C) (hY : Y ∈ C) : X ⊆ Y ∨ Y ⊆ X := by
  exact hC.total hX hY
```

鎖の二つの元は比較可能を証明できました。

## 25. 鎖の極大元は鎖の上界になる

Maximal は集合への所属と極大性を表します。鎖では比較可能性があるため、鎖の極大元は最大元でもあります。

```lean
example (C : Set (Set (Fin 3))) (hC : IsChain (fun X Y : Set (Fin 3) => X ≤ Y) C) (M : Set (Fin 3)) (hM : Maximal (fun X => X ∈ C) M) : ∀ X ∈ C, X ⊆ M := by
  intro X hX
  rcases TextII.choiceChainComparable C hC X M hX hM.1 with hXM | hMX
  exact hXM
  exact hM.2 hX hMX
```

鎖の極大元は鎖の上界になるを証明できました。

## 26. 有限非空の鎖は極大元を持つ

ここでは鎖という仮定はまだ必要ありません。有限半順序集合の非空部分集合の極大元の存在定理を利用します。

```lean
example (C : Set (Set (Fin 3))) (hne : C.Nonempty) : ∃ M : Set (Fin 3), Maximal (fun X => X ∈ C) M := by
  have hfin : C.Finite := Set.toFinite C
  exact Set.Finite.exists_maximal hfin hne
```

有限非空の鎖は極大元を持つを証明できました。

## 27. 演習24.3(3)：全ての鎖が上界を持つ

演習24.3(3)：全ての鎖が上界を持つ。仮定と証明目標を確認しましょう。

```lean
example (C : Set (Set (Fin 3))) (hSub : C ⊆ TextII.properThree) (hChain : IsChain (fun X Y : Set (Fin 3) => X ≤ Y) C) : ∃ M ∈ TextII.properThree, ∀ X ∈ C, X ⊆ M := by
  classical
  by_cases hne : C.Nonempty
  rcases TextII.finiteChainMaximal C hne with ⟨M, hM⟩
  refine ⟨M, hSub hM.1, ?_⟩
  exact TextII.chainMaximalUpper C hChain M hM
  refine ⟨∅, TextII.properThreeEmpty, ?_⟩
  intro X hX
  exact False.elim (hne ⟨X, hX⟩)
```

演習24.3(3)：全ての鎖が上界を持つを証明できました。

## 28. Zornの補題：三元集合の真部分集合の極大元

Zorn の補題が保証するのは極大元です。最大元とは異なります。この半順序集合は二元部分集合を三つ極大元として持ち、最大元はありません。

```lean
example : ∃ M : Set (Fin 3), Maximal (fun X => X ∈ TextII.properThree) M := by
  apply zorn_le₀ TextII.properThree
  exact TextII.properChainBound
```

Zornの補題：三元集合の真部分集合の極大元を証明できました。

## 29. 整列順序の最小元による選択：証人の性質

整列順序があれば各非空集合から最小元を選ぶ規則が得られます。ただしこの Lean 定義は Classical.choose を使います。ZF 上の選択公理の導出を公理依存性まで再現するものではありません。

```lean
example {ι α : Type*} (r : α → α → Prop) (hw : TextII.HasLeastMembers r) (A : ι → Set α) (hA : ∀ i, (A i).Nonempty) (i : ι) : TextII.leastChoice r hw A hA i ∈ A i ∧ ∀ x ∈ A i, r (TextII.leastChoice r hw A hA i) x := by
  exact Classical.choose_spec (hw (A i) (hA i))
```

整列順序の最小元による選択：証人の性質を証明できました。

## 30. 演習24.3(4)-A：最小元を選ぶと選択関数になる

演習24.3(4)-A：最小元を選ぶと選択関数になる。仮定と証明目標を確認しましょう。

```lean
example {ι α : Type*} (r : α → α → Prop) (hw : TextII.HasLeastMembers r) (A : ι → Set α) (hA : ∀ i, (A i).Nonempty) : TextII.IsChoiceFunction A (TextII.leastChoice r hw A hA) := by
  intro i
  exact (TextII.leastChoiceSpec r hw A hA i).1
```

演習24.3(4)-A：最小元を選ぶと選択関数になるを証明できました。

## 31. 演習24.3(4)-B：反対称性から最小元は一意

演習24.3(4)-B：反対称性から最小元は一意。仮定と証明目標を確認しましょう。

```lean
example {α : Type*} (r : α → α → Prop) (hanti : TextII.RelAntisymm r) (S : Set α) (a b : α) (ha : a ∈ S) (hb : b ∈ S) (hminA : ∀ x ∈ S, r a x) (hminB : ∀ x ∈ S, r b x) : a = b := by
  have hab : r a b := hminA b hb
  have hba : r b a := hminB a ha
  exact hanti a b hab hba
```

演習24.3(4)-B：反対称性から最小元は一意を証明できました。

## 32. 演習24.3(4)-C：最小元の存在条件から選択関数の存在

演習24.3(4)-C：最小元の存在条件から選択関数の存在。仮定と証明目標を確認しましょう。

```lean
example {ι α : Type*} (r : α → α → Prop) (hw : TextII.HasLeastMembers r) (A : ι → Set α) (hA : ∀ i, (A i).Nonempty) : ∃ c : ι → α, TextII.IsChoiceFunction A c := by
  refine ⟨TextII.leastChoice r hw A hA, ?_⟩
  exact TextII.leastChoiceValid r hw A hA
```

ZF では整列順序による一意な最小元のグラフを分出で作れます。ここでの Lean コードはその構成を表現しますが、Classical.choose に依存します。

## 33. 発展：零イデアルは真のイデアル

ここからは環論の先取りです。CommRing は単位元を持つ可換環、Nontrivial は0と1が異なる非自明性を保証します。ProperIdeal は教科書の四つの条件を直接表した学習用の定義です。

```lean
example {R : Type*} [CommRing R] [Nontrivial R] : TextII.ProperIdeal ({0} : Set R) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  exact Set.mem_singleton_iff.mpr rfl
  intro a b ha hb
  have ha0 : a = 0 := Set.mem_singleton_iff.mp ha
  have hb0 : b = 0 := Set.mem_singleton_iff.mp hb
  apply Set.mem_singleton_iff.mpr
  rw [ha0, hb0, add_zero]
  intro r a ha
  have ha0 : a = 0 := Set.mem_singleton_iff.mp ha
  apply Set.mem_singleton_iff.mpr
  rw [ha0, mul_zero]
  intro h1
  exact one_ne_zero (Set.mem_singleton_iff.mp h1)
```

発展：零イデアルは真のイデアルを証明できました。

## 34. 鎖の合併：0を含む

⋃₀ C は集合として与えられた族 C の合併です。Set.mem_sUnion は合併に属することを、族のある元に属することに帰着します。

```lean
example {R : Type*} [CommRing R] (C : Set (Set R)) (hP : ∀ I ∈ C, TextII.ProperIdeal I) (hne : C.Nonempty) : (0 : R) ∈ ⋃₀ C := by
  rcases hne with ⟨J, hJ⟩
  exact Set.mem_sUnion.mpr ⟨J, hJ, (hP J hJ).1⟩
```

鎖の合併：0を含むを証明できました。

## 35. 鎖の合併：加法の閉性

加法の閉性を示すには、別々のイデアルに属する二つの元を同じイデアルに入れる必要があります。ここで鎖の仮定が重要です。

```lean
example {R : Type*} [CommRing R] (C : Set (Set R)) (hP : ∀ I ∈ C, TextII.ProperIdeal I) (hC : IsChain (fun I J : Set R => I ≤ J) C) (a b : R) (ha : a ∈ ⋃₀ C) (hb : b ∈ ⋃₀ C) : a + b ∈ ⋃₀ C := by
  rcases Set.mem_sUnion.mp ha with ⟨I, hI, haI⟩
  rcases Set.mem_sUnion.mp hb with ⟨J, hJ, hbJ⟩
  rcases hC.total hI hJ with hIJ | hJI
  exact Set.mem_sUnion.mpr ⟨J, hJ, (hP J hJ).2.1 a b (hIJ haI) hbJ⟩
  exact Set.mem_sUnion.mpr ⟨I, hI, (hP I hI).2.1 a b haI (hJI hbJ)⟩
```

鎖の合併：加法の閉性を証明できました。

## 36. 鎖の合併：環の元による乗法の閉性

鎖の合併：環の元による乗法の閉性。仮定と証明目標を確認しましょう。

```lean
example {R : Type*} [CommRing R] (C : Set (Set R)) (hP : ∀ I ∈ C, TextII.ProperIdeal I) (r a : R) (ha : a ∈ ⋃₀ C) : r * a ∈ ⋃₀ C := by
  rcases Set.mem_sUnion.mp ha with ⟨J, hJ, haJ⟩
  exact Set.mem_sUnion.mpr ⟨J, hJ, (hP J hJ).2.2.1 r a haJ⟩
```

鎖の合併：環の元による乗法の閉性を証明できました。

## 37. 鎖の合併：1を含まない

鎖の合併：1を含まない。仮定と証明目標を確認しましょう。

```lean
example {R : Type*} [CommRing R] (C : Set (Set R)) (hP : ∀ I ∈ C, TextII.ProperIdeal I) : (1 : R) ∉ ⋃₀ C := by
  intro h1
  rcases Set.mem_sUnion.mp h1 with ⟨J, hJ, h1J⟩
  exact (hP J hJ).2.2.2 h1J
```

鎖の合併：1を含まないを証明できました。

## 38. 非空の鎖の合併は真のイデアル

非空の鎖の合併は真のイデアル。仮定と証明目標を確認しましょう。

```lean
example {R : Type*} [CommRing R] (C : Set (Set R)) (hP : ∀ I ∈ C, TextII.ProperIdeal I) (hC : IsChain (fun I J : Set R => I ≤ J) C) (hne : C.Nonempty) : TextII.ProperIdeal (⋃₀ C) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  exact TextII.idealUnionZero C hP hne
  intro a b ha hb
  exact TextII.idealUnionAdd C hP hC a b ha hb
  intro r a ha
  exact TextII.idealUnionMul C hP r a ha
  exact TextII.idealUnionNotOne C hP
```

非空の鎖の合併は真のイデアルを証明できました。

## 39. 合併は族の各元を含む

合併は族の各元を含む。仮定と証明目標を確認しましょう。

```lean
example {R : Type*} [CommRing R] (C : Set (Set R)) (J : Set R) (hJ : J ∈ C) : J ⊆ ⋃₀ C := by
  intro a ha
  exact Set.mem_sUnion.mpr ⟨J, hJ, ha⟩
```

合併は族の各元を含むを証明できました。

## 40. 反例：2の倍数と3の倍数の和集合はイデアルでない

二つのイデアルの和集合が常にイデアルになるわけではありません。2の倍数と3の倍数の和集合は加法の閉性を満たしません。

```lean
example : ¬ TextII.ProperIdeal (TextII.choiceMultiples 2 ∪ TextII.choiceMultiples 3) := by
  intro h
  have h2 : (2 : ℤ) ∈ TextII.choiceMultiples 2 ∪ TextII.choiceMultiples 3 := Or.inl ⟨1, by norm_num⟩
  have h3 : (3 : ℤ) ∈ TextII.choiceMultiples 2 ∪ TextII.choiceMultiples 3 := Or.inr ⟨1, by norm_num⟩
  have h5 := h.2.1 2 3 h2 h3
  change (2 : ℤ) ∣ (2 + 3) ∨ (3 : ℤ) ∣ (2 + 3) at h5
  norm_num at h5
```

反例：2の倍数と3の倍数の和集合はイデアルでないを証明できました。

## 41. 任意の真のイデアルの鎖は上界を持つ

任意の真のイデアルの鎖は上界を持つ。仮定と証明目標を確認しましょう。

```lean
example {R : Type*} [CommRing R] [Nontrivial R] (C : Set (Set R)) (hSub : C ⊆ TextII.properIdeals) (hC : IsChain (fun I J : Set R => I ≤ J) C) : ∃ M ∈ TextII.properIdeals, ∀ J ∈ C, J ⊆ M := by
  classical
  by_cases hne : C.Nonempty
  refine ⟨⋃₀ C, ?_, ?_⟩
  exact TextII.chainUnionProper C (fun J hJ => hSub hJ) hC hne
  intro J hJ
  exact TextII.idealUnionBound C J hJ
  refine ⟨({0} : Set R), TextII.zeroProperIdeal, ?_⟩
  intro J hJ
  exact False.elim (hne ⟨J, hJ⟩)
```

任意の真のイデアルの鎖は上界を持つを証明できました。

## 42. 命題24.4：Zornの補題による極大イデアルの存在

真のイデアル全体の半順序集合に対し、空の鎖と非空の鎖の上界を準備しました。Zorn の補題がその極大元を保証します。

```lean
example {R : Type*} [CommRing R] [Nontrivial R] : ∃ M : Set R, Maximal TextII.ProperIdeal M := by
  change ∃ M : Set R, Maximal (fun X => X ∈ (TextII.properIdeals : Set (Set R))) M
  apply zorn_le₀ (TextII.properIdeals : Set (Set R))
  exact TextII.idealChainBound
```

命題24.4の証明が完成しました。環論の詳細は第VII巻で扱います。ここでは半順序集合、鎖の上界、Zorn の補題という存在証明の構造を理解してください。

