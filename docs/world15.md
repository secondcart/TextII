# 第15ワールド「像と逆像」

第28回・Math215 第II巻 第15章（188〜192ページ、演習15.4・15.5）。

## 学習方針

像は入力の存在、逆像は固定した入力の値の所属です。逆像と集合演算、像と共通部分、単射・全射と往復の等号を定義から証明します。講座の平方の評価を下側・上側に分け、区間の像を一般化して再利用します。像と逆像の記法は `f '' S` と `f ⁻¹' T` です。`open Set` を用います。

## 1. 像の所属条件（★☆☆）

第13回で学んだ Set.image を f に続く二つのシングルクォーテーションで表します。出力 y が像に属するとは、S 内の入力が y を与えることです。

```lean
example {α β : Type*} (f : α → β) (S : Set α) (y : β) : y ∈ f '' S ↔ ∃ x ∈ S, f x = y := by
  rfl
```

像の所属は存在量化です。

## 2. 像への所属を証明する（★☆☆）

入力 x が S に属するなら、出力 f x は S の像に属します。

```lean
example {α β : Type*} (f : α → β) (S : Set α) (x : α) (hx : x ∈ S) : f x ∈ f '' S := by
  change ∃ a ∈ S, f a = f x
  refine ⟨x, ?_, ?_⟩
  exact hx
  rfl
```

証人、所属、出力の等号をそろえます。

## 3. 逆像の所属条件（★☆☆）

逆像 f ⁻¹' T は T に到達するすべての入力を集めた集合です。逆写像の存在は不要です。

```lean
example {α β : Type*} (f : α → β) (T : Set β) (x : α) : x ∈ f ⁻¹' T ↔ f x ∈ T := by
  rfl
```

逆像では固定された入力の値の所属を調べます。

## 4. 逆像への所属を証明する（★☆☆）

像の場合と違い、存在命題の証人を選ぶ必要はありません。

```lean
example {α β : Type*} (f : α → β) (T : Set β) (x : α) (hx : f x ∈ T) : x ∈ f ⁻¹' T := by
  change f x ∈ T
  exact hx
```

逆像の定義を確認しました。

## 5. 逆写像による像と逆像（★★★）

前回の両側の逆写像の条件を使います。逆像そのものは全単射性なしに定義できますが、逆写像があればその像と一致します。

```lean
example {α β : Type*} (f : α → β) (g : β → α) (hl : Function.LeftInverse g f) (hr : Function.RightInverse g f) (T : Set β) : f ⁻¹' T = g '' T := by
  apply Set.ext
  intro x
  change f x ∈ T ↔ ∃ y ∈ T, g y = x
  constructor
  intro hx
  refine ⟨f x, hx, ?_⟩
  exact hl x
  intro h
  rcases h with ⟨y, hy, hgy⟩
  rw [← hgy, hr y]
  exact hy
```

同じ記号を使う理由を、二つの逆写像の条件から説明できました。

## 6. 準備：非負の二数の積（★☆☆）

平方の大小を示す際、差を積に分解して符号を調べます。

```lean
example (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) : 0 ≤ a * b := by
  exact mul_nonneg ha hb
```

非負性の補助定理を準備しました。

## 7. 準備：平方の上界から下側の境界（★★★）

r が非負のとき、平方の上界から x が -r より小さくないことを示します。

```lean
example (x r : ℝ) (hr : 0 ≤ r) (h : x ^ 2 ≤ r ^ 2) : -r ≤ x := by
  by_contra hn
  have hlt : x < -r := lt_of_not_ge hn
  have h1 : 0 < -r - x := by linarith
  have h2 : 0 < r - x := by linarith
  have hp : 0 < (-r - x) * (r - x) := mul_pos h1 h2
  nlinarith only [h, hp]
```

因数分解して積の符号を調べる証明です。

## 8. 準備：平方の上界から上側の境界（★★★）

前問と対になる上側の境界の証明です。

```lean
example (x r : ℝ) (hr : 0 ≤ r) (h : x ^ 2 ≤ r ^ 2) : x ≤ r := by
  by_contra hn
  have hlt : r < x := lt_of_not_ge hn
  have h1 : 0 < x - r := by linarith
  have h2 : 0 < x + r := by linarith
  have hp : 0 < (x - r) * (x + r) := mul_pos h1 h2
  nlinarith only [h, hp]
```

二つの境界がそろいました。

## 9. 平方の上界と区間の同値（★★★）

講座の補助定理 sqLeBound を、二つの境界を別々に示した後にまとめます。

```lean
example (x r : ℝ) (hr : 0 ≤ r) : x ^ 2 ≤ r ^ 2 ↔ -r ≤ x ∧ x ≤ r := by
  constructor
  intro h
  constructor
  exact TextII.sqLeLower x r hr h
  exact TextII.sqLeUpper x r hr h
  intro h
  rcases h with ⟨hl, hu⟩
  have h1 : 0 ≤ x + r := by linarith
  have h2 : 0 ≤ r - x := by linarith
  have hp : 0 ≤ (x + r) * (r - x) := mul_nonneg h1 h2
  nlinarith only [hp]
```

平方の不等式を一次不等式に変換できます。

## 10. 平方の下界と二つの範囲の同値（★★★）

平方が r² 以上なら、入力は -r 以下か r 以上です。積の符号に帰着する点は前問と同じです。

```lean
example (x r : ℝ) (hr : 0 ≤ r) : r ^ 2 ≤ x ^ 2 ↔ x ≤ -r ∨ r ≤ x := by
  constructor
  intro h
  by_cases hl : x ≤ -r
  exact Or.inl hl
  right
  by_contra hu
  have hl' : -r < x := lt_of_not_ge hl
  have hu' : x < r := lt_of_not_ge hu
  have h1 : 0 < x + r := by linarith
  have h2 : 0 < r - x := by linarith
  have hp : 0 < (x + r) * (r - x) := mul_pos h1 h2
  nlinarith only [h, hp]
  intro h
  rcases h with hl | hu
  have h1 : 0 ≤ -r - x := by linarith
  have h2 : 0 ≤ r - x := by linarith
  have hp : 0 ≤ (-r - x) * (r - x) := mul_nonneg h1 h2
  nlinarith only [hp]
  have h1 : 0 ≤ x - r := by linarith
  have h2 : 0 ≤ x + r := by linarith
  have hp : 0 ≤ (x - r) * (x + r) := mul_nonneg h1 h2
  nlinarith only [hp]
```

平方の上界は区間、下界は二つの範囲を与えます。

## 11. 準備：半径2の上界（★★☆）

例15.1で使う具体的な補助定理を準備します。

```lean
example (x : ℝ) : x ^ 2 ≤ 4 ↔ -2 ≤ x ∧ x ≤ 2 := by
  have h := TextII.sqLeBound x 2 (by norm_num)
  norm_num at h
  exact h
```

抽象的な定理を具体的な数値に適用します。

## 12. 準備：半径1の下界（★★☆）

平方が1以上となる範囲を準備します。

```lean
example (x : ℝ) : 1 ≤ x ^ 2 ↔ x ≤ -1 ∨ 1 ≤ x := by
  have h := TextII.boundLeSq x 1 (by norm_num)
  have hone : (1 : ℝ) ^ 2 = 1 := by norm_num
  rw [hone] at h
  exact h
```

次の逆像の計算で使います。

## 13. 区間の像：負の平方根を選ぶ一般形（★★★）

例15.1と演習15.5で同じ証明を使えるよう、0 ≤ s ≤ r の閉区間 [-r,s] の像を求めます。正の平方根は s を超える場合があるので、負の平方根を選びます。

```lean
example (r s : ℝ) (hr : 0 ≤ r) (hs : 0 ≤ s) (hsr : s ≤ r) : TextII.squareMap '' Set.Icc (-r) s = Set.Icc 0 (r ^ 2) := by
  apply Set.ext
  intro y
  change (∃ x : ℝ, (-r ≤ x ∧ x ≤ s) ∧ x ^ 2 = y) ↔ (0 ≤ y ∧ y ≤ r ^ 2)
  constructor
  intro h
  rcases h with ⟨x, ⟨hl, hu⟩, heq⟩
  have hur : x ≤ r := by linarith
  have hb : x ^ 2 ≤ r ^ 2 := (TextII.sqLeBound x r hr).mpr ⟨hl, hur⟩
  have hn : 0 ≤ x ^ 2 := sq_nonneg x
  constructor
  nlinarith only [hn, heq]
  nlinarith only [hb, heq]
  intro h
  rcases h with ⟨hy0, hyr⟩
  have hroot : 0 ≤ Real.sqrt y := Real.sqrt_nonneg y
  have hsq : (Real.sqrt y) ^ 2 = y := Real.sq_sqrt hy0
  have hb : (-Real.sqrt y) ^ 2 ≤ r ^ 2 := by nlinarith only [hsq, hyr]
  have hx := (TextII.sqLeBound (-Real.sqrt y) r hr).mp hb
  refine ⟨-Real.sqrt y, ⟨hx.1, ?_⟩, ?_⟩
  linarith only [hroot, hs]
  nlinarith only [hsq]
```

選んだ証人が指定した区間に属することまで証明しました。

## 14. 例15.1：区間 [-2,1] の像（★★☆）

例15.1の像を、前問の負の平方根を用いた一般定理から求めます。

```lean
example : TextII.squareMap '' Set.Icc (-2 : ℝ) 1 = Set.Icc 0 4 := by
  have h := TextII.squareImageInterval 2 1 (by norm_num) (by norm_num) (by norm_num)
  norm_num at h
  exact h
```

像は閉区間 [0,4] です。

## 15. 例15.1：区間 [1,4] の逆像（★★★）

像と異なり新しい入力を選ばず、固定した入力の所属条件を変形します。

```lean
example : TextII.squareMap ⁻¹' Set.Icc (1 : ℝ) 4 = Set.Icc (-2 : ℝ) (-1) ∪ Set.Icc 1 2 := by
  apply Set.ext
  intro x
  change (1 ≤ x ^ 2 ∧ x ^ 2 ≤ 4) ↔ (-2 ≤ x ∧ x ≤ -1) ∨ (1 ≤ x ∧ x ≤ 2)
  rw [TextII.oneLeSq x, TextII.sqLeTwo x]
  constructor
  intro h
  rcases h with ⟨h, hl, hu⟩
  rcases h with hn | hp
  exact Or.inl ⟨hl, hn⟩
  exact Or.inr ⟨hp, hu⟩
  intro h
  rcases h with ⟨hl, hu⟩ | ⟨hl, hu⟩
  refine ⟨Or.inl hu, hl, ?_⟩
  linarith
  refine ⟨Or.inr hl, ?_, hu⟩
  linarith
```

逆像は [-2,-1] と [1,2] の和集合です。

## 16. 負の区間の逆像は空集合（★★☆）

どの実数も負の平方を持たないので、負の区間に到達する入力は存在しません。

```lean
example : TextII.squareMap ⁻¹' Set.Icc (-4 : ℝ) (-1) = ∅ := by
  apply Set.ext
  intro x
  change (-4 ≤ x ^ 2 ∧ x ^ 2 ≤ -1) ↔ False
  constructor
  intro h
  linarith [h.2, sq_nonneg x]
  intro h
  exact False.elim h
```

逆像は空集合になる場合もあります。

## 17. 一点集合の逆像は二点になる（★★★）

平方写像は全単射ではありませんが、一点集合の逆像は求められます。

```lean
example : TextII.squareMap ⁻¹' ({4} : Set ℝ) = ({-2, 2} : Set ℝ) := by
  apply Set.ext
  intro x
  change x ^ 2 = 4 ↔ x ∈ ({-2, 2} : Set ℝ)
  rw [Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  intro h
  have h1 : x ^ 2 ≤ 4 := by nlinarith only [h]
  have hb := (TextII.sqLeTwo x).mp h1
  have h2 : (2 : ℝ) ^ 2 ≤ x ^ 2 := by nlinarith only [h]
  have hc := (TextII.boundLeSq x 2 (by norm_num)).mp h2
  rcases hc with hn | hp
  left
  linarith only [hb.1, hn]
  right
  linarith only [hb.2, hp]
  intro h
  rcases h with hn | hp
  subst x
  norm_num
  subst x
  norm_num
```

一点集合の逆像には複数の元が含まれることがあります。

## 18. 命題15.2：和集合の逆像（★☆☆）

逆像では入力が最初から固定されています。単射性も全射性も仮定しません。

```lean
example {α β : Type*} (f : α → β) (C D : Set β) : f ⁻¹' (C ∪ D) = (f ⁻¹' C) ∪ (f ⁻¹' D) := by
  apply Set.ext
  intro x
  change (f x ∈ C ∨ f x ∈ D) ↔ (f x ∈ C ∨ f x ∈ D)
  rfl
```

逆像は和集合と両立します。

## 19. 命題15.2：共通部分の逆像（★☆☆）

逆像では入力が最初から固定されています。単射性も全射性も仮定しません。

```lean
example {α β : Type*} (f : α → β) (C D : Set β) : f ⁻¹' (C ∩ D) = (f ⁻¹' C) ∩ (f ⁻¹' D) := by
  apply Set.ext
  intro x
  change (f x ∈ C ∧ f x ∈ D) ↔ (f x ∈ C ∧ f x ∈ D)
  rfl
```

逆像は共通部分と両立します。

## 20. 命題15.2：補集合の逆像（★☆☆）

左辺の補集合は終域、右辺の補集合は定義域を全体集合とします。

```lean
example {α β : Type*} (f : α → β) (C : Set β) : f ⁻¹' Cᶜ = (f ⁻¹' C)ᶜ := by
  apply Set.ext
  intro x
  change (¬ f x ∈ C) ↔ (¬ f x ∈ C)
  rfl
```

型によって全体集合が区別されます。

## 21. 補足：差集合の逆像（★☆☆）

差集合についても逆像は等号を保ちます。

```lean
example {α β : Type*} (f : α → β) (C D : Set β) : f ⁻¹' (C \ D) = (f ⁻¹' C) \ (f ⁻¹' D) := by
  apply Set.ext
  intro x
  change (f x ∈ C ∧ f x ∉ D) ↔ (f x ∈ C ∧ f x ∉ D)
  rfl
```

逆像と集合演算の対応を確認しました。

## 22. 像と和集合（★★★）

像の場合は存在量化と選言を組み替えます。逆像の場合と違い、定義を展開するだけでは終わりません。

```lean
example {α β : Type*} (f : α → β) (S T : Set α) : f '' (S ∪ T) = f '' S ∪ f '' T := by
  apply Set.ext
  intro y
  change (∃ x, (x ∈ S ∨ x ∈ T) ∧ f x = y) ↔ (∃ s ∈ S, f s = y) ∨ (∃ t ∈ T, f t = y)
  constructor
  intro h
  rcases h with ⟨x, hx, heq⟩
  rcases hx with hs | ht
  left
  exact ⟨x, hs, heq⟩
  right
  exact ⟨x, ht, heq⟩
  intro h
  rcases h with ⟨s, hs, heq⟩ | ⟨t, ht, heq⟩
  exact ⟨s, Or.inl hs, heq⟩
  exact ⟨t, Or.inr ht, heq⟩
```

任意の写像で和集合の像は像の和集合と一致します。

## 23. 像と共通部分：常に成立する包含（★★☆）

共通部分から出発すると、一つの入力が両方の集合に属します。

```lean
example {α β : Type*} (f : α → β) (S T : Set α) : f '' (S ∩ T) ⊆ f '' S ∩ f '' T := by
  intro y hy
  rcases hy with ⟨x, hx, heq⟩
  constructor
  exact ⟨x, hx.1, heq⟩
  exact ⟨x, hx.2, heq⟩
```

二つの像で同じ証人を再利用できることが包含の理由です。

## 24. 単射なら共通部分の像で等号（★★★）

逆向きの包含では別々の入力が現れます。単射性により同じ入力だと示せます。

```lean
example {α β : Type*} (f : α → β) (hf : Function.Injective f) (S T : Set α) : f '' (S ∩ T) = f '' S ∩ f '' T := by
  apply Set.Subset.antisymm
  exact TextII.imageInterSubset f S T
  intro y hy
  rcases hy with ⟨⟨s, hs, hsy⟩, ⟨t, ht, hty⟩⟩
  have heq : f s = f t := hsy.trans hty.symm
  have hst : s = t := hf heq
  subst t
  exact ⟨s, ⟨hs, ht⟩, hsy⟩
```

単射性が二つの証人を一つにまとめます。

## 25. 反例の準備：-1 の像に 1 が属する（★☆☆）

例15.3の反例を作るための最初の所属証明です。

```lean
example : (1 : ℝ) ∈ TextII.squareMap '' ({-1} : Set ℝ) := by
  refine ⟨-1, ?_, ?_⟩
  rfl
  change (-1 : ℝ) ^ 2 = 1
  norm_num
```

-1 は出力 1 を与えます。

## 26. 反例の準備：1 の像に 1 が属する（★☆☆）

例15.3の反例を作るための二番目の所属証明です。

```lean
example : (1 : ℝ) ∈ TextII.squareMap '' ({1} : Set ℝ) := by
  refine ⟨1, ?_, ?_⟩
  rfl
  change (1 : ℝ) ^ 2 = 1
  norm_num
```

異なる入力から同じ出力に到達しました。

## 27. 例15.3：共通部分の像の反例（★★★）

平方写像で二つの異なる一点集合を考えます。右辺にだけ現れる具体的な値 1 を使います。

```lean
example : TextII.squareMap '' (({-1} : Set ℝ) ∩ {1}) ≠ TextII.squareMap '' ({-1} : Set ℝ) ∩ TextII.squareMap '' ({1} : Set ℝ) := by
  intro h
  have hy : (1 : ℝ) ∈ TextII.squareMap '' ({-1} : Set ℝ) ∩ TextII.squareMap '' ({1} : Set ℝ) := ⟨TextII.squareImageMinusOne, TextII.squareImageOne⟩
  rw [← h] at hy
  rcases hy with ⟨x, hx, heq⟩
  have h1 : x = -1 := Set.mem_singleton_iff.mp hx.1
  have h2 : x = 1 := Set.mem_singleton_iff.mp hx.2
  linarith
```

一般の写像では逆向きの包含が成立しないことを示しました。

## 28. 演習15.4-A：像の逆像への包含（★☆☆）

像を取って逆像を取ると、元の入力は必ず含まれます。

```lean
example {α β : Type*} (f : α → β) (S : Set α) : S ⊆ f ⁻¹' (f '' S) := by
  intro x hx
  change f x ∈ f '' S
  exact TextII.imageIntro f S x hx
```

像の逆像は元の集合より小さくなりません。

## 29. 演習15.4-B：等号が成立しない例（★★☆）

平方写像で S を 1 だけの一点集合とします。1 と -1 は同じ値を取るため、像の逆像には -1 も含まれます。

```lean
example : TextII.squareMap ⁻¹' (TextII.squareMap '' ({1} : Set ℝ)) ≠ ({1} : Set ℝ) := by
  intro h
  have hx : (-1 : ℝ) ∈ TextII.squareMap ⁻¹' (TextII.squareMap '' ({1} : Set ℝ)) := ⟨1, rfl, TextII.squareEqualValues⟩
  rw [h] at hx
  have hbad : (-1 : ℝ) = 1 := Set.mem_singleton_iff.mp hx
  norm_num at hbad
```

像の逆像には元の集合になかった入力が追加されることがあります。

## 30. 単射なら像の逆像は元の集合（★★★）

単射の場合は余計な入力が追加されません。

```lean
example {α β : Type*} (f : α → β) (hf : Function.Injective f) (S : Set α) : f ⁻¹' (f '' S) = S := by
  apply Set.Subset.antisymm
  intro x hx
  change f x ∈ f '' S at hx
  rcases hx with ⟨s, hs, heq⟩
  have he : s = x := hf heq
  rw [← he]
  exact hs
  exact TextII.subsetPreimageImage f S
```

単射性が像の逆像の等号を保証します。

## 31. すべての像の逆像の等号から単射性（★★★）

演習15.4の解答にある逆方向です。すべての部分集合について等号が成立するという仮定を、一点集合に適用します。

```lean
example {α β : Type*} (f : α → β) (h : ∀ S : Set α, f ⁻¹' (f '' S) = S) : Function.Injective f := by
  intro a b hab
  have hb : b ∈ f ⁻¹' (f '' ({a} : Set α)) := ⟨a, rfl, hab⟩
  rw [h {a}] at hb
  exact (Set.mem_singleton_iff.mp hb).symm
```

集合の等号による単射性の特徴付けができました。

## 32. 演習15.5-A：逆像の像からの包含（★★☆）

演習15.4とは操作の順序が反対です。今度は終域の部分集合から始めます。

```lean
example {α β : Type*} (f : α → β) (T : Set β) : f '' (f ⁻¹' T) ⊆ T := by
  intro y hy
  rcases hy with ⟨x, hx, heq⟩
  change f x ∈ T at hx
  rw [heq] at hx
  exact hx
```

逆像の像は元の集合より大きくなりません。

## 33. 演習15.5-B：区間 [-1,1] の逆像（★★★）

平方の非負性から下側の条件は自動的に成立します。

```lean
example : TextII.squareMap ⁻¹' Set.Icc (-1 : ℝ) 1 = Set.Icc (-1 : ℝ) 1 := by
  apply Set.ext
  intro x
  change (-1 ≤ x ^ 2 ∧ x ^ 2 ≤ 1) ↔ (-1 ≤ x ∧ x ≤ 1)
  have hb := TextII.sqLeBound x 1 (by norm_num)
  have hone : (1 : ℝ) ^ 2 = 1 := by norm_num
  rw [hone] at hb
  constructor
  intro h
  exact hb.mp h.2
  intro h
  constructor
  linarith [sq_nonneg x]
  exact hb.mpr h
```

逆像は [-1,1] です。

## 34. 演習15.5-C：区間 [-1,1] の像（★★☆）

例15.1で負の平方根を選んだ証明を再利用します。

```lean
example : TextII.squareMap '' Set.Icc (-1 : ℝ) 1 = Set.Icc 0 1 := by
  have h := TextII.squareImageInterval 1 1 (by norm_num) (by norm_num) (by norm_num)
  norm_num at h
  exact h
```

逆像の像を求める準備ができました。

## 35. 演習15.5-D：逆像の像の反例（★★☆）

逆像は [-1,1] ですが、その像は [0,1] です。元の区間にある負の値が失われます。

```lean
example : TextII.squareMap '' (TextII.squareMap ⁻¹' Set.Icc (-1 : ℝ) 1) ≠ Set.Icc (-1 : ℝ) 1 := by
  rw [TextII.squarePreimageUnit, TextII.squareImageUnit]
  intro h
  have hx : (-1 : ℝ) ∈ Set.Icc (-1 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  rw [← h] at hx
  change 0 ≤ (-1 : ℝ) ∧ (-1 : ℝ) ≤ 1 at hx
  linarith only [hx.1]
```

逆像の像が真部分集合になる具体例を示しました。

## 36. 全射なら逆像の像は元の集合（★★★）

全射なら終域に到達できない元がないので、逆像の像で元の集合に戻れます。

```lean
example {α β : Type*} (f : α → β) (hf : Function.Surjective f) (T : Set β) : f '' (f ⁻¹' T) = T := by
  apply Set.Subset.antisymm
  exact TextII.imagePreimageSubset f T
  intro y hy
  rcases hf y with ⟨x, heq⟩
  refine ⟨x, ?_, heq⟩
  change f x ∈ T
  rw [heq]
  exact hy
```

像の逆像には単射性、逆像の像には全射性が関係します。

## 37. 補足：逆像の像は値域との共通部分（★★★）

逆像を取ってから像を取ると、T のうち実際に値として現れる元だけが残ります。

```lean
example {α β : Type*} (f : α → β) (T : Set β) : f '' (f ⁻¹' T) = T ∩ Set.range f := by
  apply Set.ext
  intro y
  constructor
  intro h
  rcases h with ⟨x, hx, heq⟩
  constructor
  change f x ∈ T at hx
  rw [← heq]
  exact hx
  exact ⟨x, heq⟩
  intro h
  rcases h with ⟨hy, ⟨x, heq⟩⟩
  refine ⟨x, ?_, heq⟩
  change f x ∈ T
  rw [heq]
  exact hy
```

全射の場合に等号が成立する理由も、この定理から説明できます。

## 38. 総仕上げ：全単射なら二つの操作で元に戻る（★☆☆）

これまでに証明した二つの一般定理を全単射に適用します。

```lean
example {α β : Type*} (f : α → β) (hf : Function.Bijective f) (S : Set α) (T : Set β) : f ⁻¹' (f '' S) = S ∧ f '' (f ⁻¹' T) = T := by
  constructor
  exact TextII.preimageImageOfInjective f hf.1 S
  exact TextII.imagePreimageOfSurjective f hf.2 T
```

像と逆像の定義、集合演算、単射性・全射性の関係を確認しました。次は合成と単射・全射に進みます。

## 確認問題（紙上で考える）

1. 像の所属に必要な条件は何か。
2. 逆像に全単射性は必要か。
3. 平方写像で [-2,1] の像は何か。
4. [1,4] の逆像は何か。
5. 逆像と共通部分の等号はいつ成立するか。
6. 像と共通部分ではどちら向きの包含が常に成立するか。
7. 像の逆像が元に戻ることを保証する性質は何か。
8. 逆像の像が元に戻ることを保証する性質は何か。

解答：1. S に属する入力が存在し、その値が指定された出力になる。2. 不要。3. [0,4]。4. [-2,-1] ∪ [1,2]。5. 任意の写像で成立。6. 共通部分の像から像の共通部分への包含。7. 単射性。8. 全射性。

次回：合成と単射・全射。像の共通部分の等号から単射性を導く逆方向、および全射性の逆方向の特徴付けは講座の予告どおり後の範囲に残します。
