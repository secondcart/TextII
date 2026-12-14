# 第17ワールド：有限集合と無限集合

Math215 第II巻 第17章（198〜204ページ）、第30回講座。

命題17.2は帰納法を分割して証明します。補題17.3は講座と同様に既存の有限型の理論を利用します。Dedekind無限の逆方向は今回の範囲外です。

## 1. Fin n の元に含まれる範囲の証明

教科書の番号は1から n、Leanの Fin n は0から n-1です。i.val は自然数、i.isLt は i.val < n の証明です。

```lean
example (n : ℕ) (i : Fin n) : i.val < n := by
  exact i.isLt
```

型の中に範囲条件が含まれています。

## 2. Fin 0 に元は存在しない

Nonempty は対象が少なくとも一つ存在するという命題です。Fin 0 の元が存在すると矛盾します。

```lean
example : ¬ Nonempty (Fin 0) := by
  intro h
  rcases h with ⟨i⟩
  have hi : i.val < 0 := i.isLt
  omega
```

Fin.elim0 i でも空型から任意の結論を得られます。

## 3. Fin n は有限型

Finite α は有限性を表す命題で、Fintype α は全要素の列挙データを持つ型クラスです。infer_instance は既存の型クラスの証明を探索します。

```lean
example (n : ℕ) : Finite (Fin n) := by
  infer_instance
```

Finite は具体的な列挙を保持しません。

## 4. Fin n の要素数

Fintype.card は列挙データをもとに要素数を表します。第13回で学んだ Fintype.card_fin を使います。

```lean
example (n : ℕ) : Fintype.card (Fin n) = n := by
  simp only [Fintype.card_fin]
```

Fin n は n 個の元を持ちます。

## 5. 有限性から番号付けを得る

有限であることと列挙データは違います。letI で局所的な型クラスの情報を追加できます。Nonempty (α ≃ β) は全単射が存在するという命題で、α ≃ β は全単射と逆写像を持つ構造の型です。

```lean
example {α : Type*} [Finite α] : ∃ n : ℕ, Nonempty (α ≃ Fin n) := by
  letI : Fintype α := Fintype.ofFinite α
  refine ⟨Fintype.card α, ?_⟩
  exact ⟨Fintype.equivFin α⟩
```

有限集合の定義に対応する番号付けを得ました。

## 6. 対応する元を除く：順方向の値

全単射 e の定義域から p を除き、終域から e p を除きます。e.injective は単射性です。

```lean
example {α β : Type*} (e : α ≃ β) (p : α) (x : {x : α // x ≠ p}) : e x.val ≠ e p := by
  intro h
  exact x.property (e.injective h)
```

除いた元に到達しないことを確認しました。

## 7. 対応する元を除く：逆方向の値

逆写像 e.symm も、除いた元に到達しないことを示します。e.apply_symm_apply y は e (e.symm y) = y です。

```lean
example {α β : Type*} (e : α ≃ β) (p : α) (y : {y : β // y ≠ e p}) : e.symm y.val ≠ p := by
  intro h
  have heq : e (e.symm y.val) = e p := congrArg (fun x : α => e x) h
  rw [e.apply_symm_apply] at heq
  exact y.property heq
```

逆方向も指定された部分型に値を取ります。

## 8. 対応する元を除く：全単射の構成

removePair は順方向と逆方向の写像を部分型に制限し、両側の逆写像条件を Subtype.ext と元の全単射から証明した構造です。定義は補助教材にも収録します。

```lean
example {α β : Type*} (e : α ≃ β) (p : α) (x : {x : α // x ≠ p}) : (TextII.removePair e p x).val = e x.val := by
  rfl
```

値の条件を保ちながら全単射を制限しました。

## 9. 対応する元を除く：左逆写像

部分型の等号は元の値の等号に帰着できます。

```lean
example {α β : Type*} (e : α ≃ β) (p : α) (x : {x : α // x ≠ p}) : (TextII.removePair e p).symm (TextII.removePair e p x) = x := by
  apply Subtype.ext
  exact e.symm_apply_apply x.val
```

除いた後も逆写像条件が成立します。

## 10. 対応する元を除く：右逆写像

逆方向についても同じ考え方を確認します。

```lean
example {α β : Type*} (e : α ≃ β) (p : α) (y : {y : β // y ≠ e p}) : TextII.removePair e p ((TextII.removePair e p).symm y) = y := by
  apply Subtype.ext
  exact e.apply_symm_apply y.val
```

両側の逆写像条件を確認しました。

## 11. 番号を一つ除いて詰め直す

finSuccAboveEquiv p は Fin n から Fin (n+1) の p を除いた部分型への全単射です。教科書の番号を詰める写像はその逆向きです。

```lean
example (n : ℕ) (p : Fin (n + 1)) : Nonempty (Fin n ≃ {x : Fin (n + 1) // x ≠ p}) := by
  exact ⟨finSuccAboveEquiv p⟩
```

どの番号を除いても一つ少ない番号の集合になります。

## 12. 帰納法の準備：一つ小さい全単射

三つの全単射を合成します。e.trans d は e を適用してから d を適用する合成です。Fin.last m と e (Fin.last m) を取り除きます。

```lean
example (m n : ℕ) (e : Fin (m + 1) ≃ Fin (n + 1)) : Nonempty (Fin m ≃ Fin n) := by
  exact ⟨TextII.smallerFinEquiv m n e⟩
```

帰納法の仮定を使うために、両方を一つ小さくしました。

## 13. 命題17.2：帰納法の基底段階

Fin 0 と Fin n の全単射があれば n = 0 です。n=0 と後続の場合に分けます。

```lean
example : ∀ n : ℕ, (Fin 0 ≃ Fin n) → 0 = n := by
  intro n e
  cases n
  rfl
  exact Fin.elim0 (e.symm 0)
```

空の集合と全単射になる番号の集合も空です。

## 14. 命題17.2：両方が後続の場合

帰納法の仮定 ih は任意の n に対する命題です。小さい全単射を作り、ih を適用します。

```lean
example (m n : ℕ) (ih : ∀ k : ℕ, (Fin m ≃ Fin k) → m = k) (e : Fin (m + 1) ≃ Fin (n + 1)) : m + 1 = n + 1 := by
  have h : m = n := ih n (TextII.smallerFinEquiv m n e)
  exact congrArg Nat.succ h
```

n を一般化しているため、帰納法の仮定に一つ小さい番号を渡せます。

## 15. 命題17.2：帰納段階

Fin (m+1) は空ではありません。n が0なら矛盾し、後続なら前問の定理を適用します。

```lean
example (m : ℕ) (ih : ∀ n : ℕ, (Fin m ≃ Fin n) → m = n) : ∀ n : ℕ, (Fin (m + 1) ≃ Fin n) → m + 1 = n := by
  intro n e
  cases n
  exact Fin.elim0 (e 0)
  exact TextII.finSizeSuccSucc m _ ih e
```

基底と帰納段階を組み合わせる準備ができました。

## 16. 命題17.2：要素数の一意性

P(m) を「任意の n について Fin m と Fin n が全単射なら m = n」とします。Nat.rec は基底段階と帰納段階から P(m) を証明する自然数の帰納原理です。ゲームでは一行入力のため既に証明した段階を組み合わせます。

```lean
example (m : ℕ) : ∀ n : ℕ, (Fin m ≃ Fin n) → m = n := by
  exact Nat.rec (motive := fun k => ∀ n : ℕ, (Fin k ≃ Fin n) → k = n) TextII.finSizeZero TextII.finSizeStep m
```

要素数の一意性を数学的帰納法で証明しました。card_congr は使っていません。

## 17. 二つの番号付けの個数は等しい

u : Fin m ≃ α と v : Fin n ≃ α を合成し、Fin m ≃ Fin n を作ります。

```lean
example {α : Type*} (m n : ℕ) (u : Fin m ≃ α) (v : Fin n ≃ α) : m = n := by
  exact TextII.finEquivSize m n (u.trans v.symm)
```

数える方法によって要素数は変わりません。

## 18. 既存定理による要素数の一致

命題17.2の数学的な証明を済ませたので、Mathlibの既存定理を利用する別解も学びます。

```lean
example {α β : Type*} [Fintype α] [Fintype β] (e : α ≃ β) : Fintype.card α = Fintype.card β := by
  exact Fintype.card_congr e
```

以降は必要に応じてこの定理を再利用できます。

## 19. 部分集合の包含写像は単射

集合 S を型として使用すると、元と所属証明を持つ部分型になります。

```lean
example {α : Type*} (S : Set α) : Function.Injective (TextII.inclusion S) := by
  intro x y h
  apply Subtype.ext
  exact h
```

包含写像は元を区別します。

## 20. 命題17.4：有限集合の部分集合は有限

有限型 α への単射を使って S の有限性を示します。講座と同様、補題17.3の帰納法ではなく既存の有限型の理論を利用します。

```lean
example {α : Type*} [Finite α] (S : Set α) : Finite S := by
  exact Finite.of_injective (TextII.inclusion S) (TextII.inclusionInjective S)
```

終域が有限であることと単射性から定義域が有限になります。

## 21. 部分集合の要素数は元の集合以下

Fintype α と Fintype S は両方の列挙データです。

```lean
example {α : Type*} [Fintype α] (S : Set α) [Fintype S] : Fintype.card S ≤ Fintype.card α := by
  exact Fintype.card_le_of_injective (TextII.inclusion S) (TextII.inclusionInjective S)
```

部分集合の要素数は増えません。

## 22. 真部分集合の包含写像は全射でない

S ≠ Set.univ は S が型全体の真部分集合であることを表します。

```lean
example {α : Type*} (S : Set α) (hS : S ≠ Set.univ) : ¬ Function.Surjective (TextII.inclusion S) := by
  intro hs
  apply hS
  apply Set.ext
  intro x
  constructor
  intro hx
  change True
  exact True.intro
  intro hx
  rcases hs x with ⟨y, hy⟩
  change y.val = x at hy
  rw [← hy]
  exact y.property
```

真部分集合では到達しない元が存在します。

## 23. 真部分集合の要素数は真に小さい

包含写像は単射かつ非全射です。

```lean
example {α : Type*} [Fintype α] (S : Set α) [Fintype S] (hS : S ≠ Set.univ) : Fintype.card S < Fintype.card α := by
  exact Fintype.card_lt_of_injective_not_surjective (TextII.inclusion S) (TextII.inclusionInjective S) (TextII.inclusionNotSurj S hS)
```

命題17.6の要素数の狭義不等式を得ました。

## 24. 補題17.3：番号の部分集合の番号付け

部分集合の有限性、全単射による番号付け、要素数比較をまとめます。ここは講座と同様に既存の有限型の定理を利用する形式化です。

```lean
example (n : ℕ) (T : Set (Fin n)) : ∃ m : ℕ, Nonempty (Fin m ≃ T) ∧ m ≤ n ∧ (T ≠ Set.univ → m < n) := by
  letI : Finite T := TextII.subsetFinite T
  letI : Fintype T := Fintype.ofFinite T
  refine ⟨Fintype.card T, ⟨(Fintype.equivFin T).symm⟩, ?_, ?_⟩
  have hle := TextII.subsetCardLe T
  simp only [Fintype.card_fin] at hle
  exact hle
  intro hT
  have hlt := TextII.subsetCardLt T hT
  simp only [Fintype.card_fin] at hlt
  exact hlt
```

補題17.3の結論を一つの命題として証明しました。

## 25. 終域を像に変更した写像は全射

第16回の TextII.toRange を再利用します。元の写像 f 自体が全射である必要はありません。

```lean
example {α β : Type*} (f : α → β) : Function.Surjective (TextII.toRange f) := by
  intro y
  rcases y.property with ⟨a, ha⟩
  refine ⟨a, ?_⟩
  apply Subtype.ext
  exact ha
```

像を終域にすると全射になります。

## 26. 命題17.5：有限集合の像は有限

終域 β は無限でも構いません。

```lean
example {α β : Type*} [Finite α] (f : α → β) : Finite (Set.range f) := by
  exact Finite.of_surjective (TextII.toRange f) (TextII.toRangeSurjective f)
```

有限個の入力から得られる出力は有限個です。

## 27. 命題17.6：有限集合は真部分集合と全単射にならない

全単射があると仮定すると要素数が等しくなり、真部分集合の狭義不等式と矛盾します。

```lean
example {α : Type*} [Finite α] (S : Set α) (hS : S ≠ Set.univ) : ¬ Nonempty (α ≃ S) := by
  intro h
  rcases h with ⟨e⟩
  letI : Fintype α := Fintype.ofFinite α
  letI : Finite S := TextII.subsetFinite S
  letI : Fintype S := Fintype.ofFinite S
  have hlt := TextII.subsetCardLt S hS
  have heq := Fintype.card_congr e
  omega
```

有限集合と真部分集合は同じ大きさになりません。

## 28. 正の自然数を二倍する

TextII.PosNat は第4回で導入した正の自然数の型です。doublePos の正値性は n.property と omega で証明されています。

```lean
example (n : TextII.PosNat) : (TextII.doublePos n).val = 2 * n.val := by
  rfl
```

教科書と同様、1から始まる自然数を扱います。

## 29. 終域を正の偶数全体に変更する

positiveEvens は正の自然数の部分集合です。doubleToEvens n の値は二重の部分型になっています。

```lean
example (n : TextII.PosNat) : (TextII.doubleToEvens n).val.val = 2 * n.val := by
  rfl
```

元の自然数を取り出すには val を二回使います。

## 30. 例17.7：正の偶数への写像は単射

二重の部分型の値を取り出し、自然数の二倍の等号から入力の等号を示します。

```lean
example : Function.Injective TextII.doubleToEvens := by
  intro a b hab
  have heq : 2 * a.val = 2 * b.val := congrArg (fun y : TextII.positiveEvens => y.val.val) hab
  apply Subtype.ext
  change a.val = b.val
  omega
```

二倍しても入力の区別は失われません。

## 31. 例17.7：正の偶数への写像は全射

正の偶数の定義から証人を選び、二重の部分型の等号を二回 Subtype.ext で展開します。

```lean
example : Function.Surjective TextII.doubleToEvens := by
  intro y
  rcases y.property with ⟨n, hn⟩
  refine ⟨n, ?_⟩
  apply Subtype.ext
  apply Subtype.ext
  change 2 * n.val = y.val.val
  exact hn.symm
```

正の偶数のすべてに到達します。

## 32. 例17.7：正の自然数と正の偶数の全単射

前二問の単射性と全射性を組み合わせます。

```lean
example : Function.Bijective TextII.doubleToEvens := by
  constructor
  exact TextII.doubleEvensInjective
  exact TextII.doubleEvensSurjective
```

無限集合の真部分集合との全単射を構成しました。次に真部分集合であることを証明します。

## 33. 1 は正の偶数に属さない

正の自然数1を反例にします。

```lean
example : TextII.posOne ∉ TextII.positiveEvens := by
  intro h
  rcases h with ⟨n, hn⟩
  change 1 = 2 * n.val at hn
  omega
```

真部分集合であることを示す反例を得ました。

## 34. 正の偶数全体は真部分集合

1が正の自然数でありながら正の偶数でないことを使います。

```lean
example : TextII.positiveEvens ≠ Set.univ := by
  intro h
  apply TextII.oneNotPositiveEven
  rw [h]
  exact Set.mem_univ TextII.posOne
```

正の偶数は正の自然数全体の真部分集合です。

## 35. Dedekind無限なら無限

Dedekind無限とは自分自身の真部分集合と全単射が存在することです。逆方向は選択に関する問題を含むので今回は証明しません。既存の Infinite.of_injective_to_set を使用し、公理依存性の検証は別途必要です。

```lean
example {α : Type*} (S : Set α) (hS : S ≠ Set.univ) (e : α ≃ S) : Infinite α := by
  exact Infinite.of_injective_to_set hS e.injective
```

Dedekind無限集合は無限集合です。

## 36. 正の自然数全体は無限である

正の偶数の真部分集合性と、二倍する写像の単射性を利用します。

```lean
example : Infinite TextII.PosNat := by
  exact Infinite.of_injective_to_set TextII.evensProper TextII.doubleToEvensBijective.1
```

有限集合にはない性質が現れました。

## 37. 演習17.8-A：三元集合と二元集合

三つの相異なる元を Fin 3、二つを Fin 2 として表します。

```lean
example : ¬ Nonempty (Fin 3 ≃ Fin 2) := by
  intro h
  rcases h with ⟨e⟩
  have heq : (3 : ℕ) = 2 := TextII.finEquivSize 3 2 e
  norm_num at heq
```

有限集合は異なる個数の番号の集合と全単射になりません。

## 38. 演習17.8-B：任意の相異なる三元の要素数

第9回で利用した三元 Finset の要素数定理を再利用します。二元集合も同様に証明します。

```lean
example {α : Type*} [DecidableEq α] (a b c : α) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) : ({a, b, c} : Finset α).card = 3 ∧ ({a, b} : Finset α).card = 2 := by
  constructor
  exact Finset.card_triple_eq_three_iff.mpr ⟨hab, hac, hbc⟩
  exact Finset.card_pair_eq_two_iff.mpr hab
```

三元集合は3個、二元集合は2個です。

## 39. 演習17.8-B：三元集合と二元集合の間に全単射はない

↥ は Finset をその元からなる型として使用する記法です。要素数の等号を Finset.card に書き換えます。

```lean
example {α : Type*} [DecidableEq α] (a b c : α) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) : ¬ Nonempty (↥({a, b, c} : Finset α) ≃ ↥({a, b} : Finset α)) := by
  intro h
  rcases h with ⟨e⟩
  have heq := Fintype.card_congr e
  simp only [Fintype.card_coe] at heq
  have hc := TextII.triplePairCards a b c hab hac hbc
  rcases hc with ⟨h3, h2⟩
  omega
```

具体的な集合でも全単射がないことを証明しました。

## 40. 演習17.9準備：像へ制限しても単射

元の写像が単射なら、終域を像にしても単射性は維持されます。

```lean
example {α β : Type*} (f : α → β) (hf : Function.Injective f) : Function.Injective (TextII.toRange f) := by
  intro a b hab
  apply hf
  exact congrArg (fun y : Set.range f => y.val) hab
```

像への写像の単射性が得られました。

## 41. 演習17.9準備：像への全単射を作る

元の写像の単射性と像への全射性を組み合わせ、Equiv.ofBijective に渡します。

```lean
example {α β : Type*} (f : α → β) (hf : Function.Injective f) : Nonempty (α ≃ Set.range f) := by
  have hb : Function.Bijective (TextII.toRange f) := ⟨TextII.toRangeInjective f hf, TextII.toRangeSurjective f⟩
  exact ⟨Equiv.ofBijective (TextII.toRange f) hb⟩
```

命題17.6を適用できる形になりました。

## 42. 演習17.9：有限集合上の単射は全射

教科書の方針に従い、像が真部分集合だと仮定して命題17.6に矛盾させます。有限型一般で証明します。

```lean
example {α : Type*} [Finite α] (f : α → α) (hf : Function.Injective f) : Function.Surjective f := by
  apply (TextII.surjIffRangeUniv f).mpr
  by_contra hn
  exact TextII.noEquivProper (Set.range f) hn (TextII.toRangeEquiv f hf)
```

既存の Finite.surjective_of_injective に頼らず、命題17.6を用いて証明しました。

## 43. 演習17.9：Fin n への適用

有限型一般について証明した定理を Fin n に適用します。

```lean
example (n : ℕ) (f : Fin n → Fin n) (hf : Function.Injective f) : Function.Surjective f := by
  exact TextII.finiteSelfSurjective f hf
```

n=0 の場合も含めて成立します。

## 44. 補充：自然数の後続写像は単射

無限集合で有限集合の性質が失敗する例を扱います。Nat.succ n は n+1 です。

```lean
example : Function.Injective Nat.succ := by
  intro a b hab
  omega
```

自然数の後続写像は単射です。

## 45. 総仕上げ：自然数の後続写像は全射でない

自然数全体では単射だからといって全射であるとは限りません。0に到達できないことを示します。

```lean
example : ¬ Function.Surjective Nat.succ := by
  intro h
  rcases h 0 with ⟨a, ha⟩
  omega
```

有限性という仮定の重要性が分かりました。
