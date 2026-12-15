# 第21ワールド：Cantorの定理

第34回・Math215 第II巻 第21章（本文229〜232ページ）に対応。

第20ワールドの diagonalSet は定理名なので、今回は cantorDiagonal と命名します。SizeLT、SizeLE は第18ワールドを再利用します。

対角集合は既存の型の部分集合です。無制限な内包原理によるRussellの逆理とは矛盾する仮定が異なります。Cantorの定理では全射性の仮定が矛盾します。

普遍集合については、集合論的な宇宙を Lean の Set α で構成するのではなく、復号写像によって逆方向の単射の不存在を示します。前半の対角線証明には明示的な classical や Classical.choose は不要ですが、復号写像には選択を使用します。

## 1. 冪集合への所属条件

Set α は型 α の部分集合全体、Set.powerset A は指定された集合 A の部分集合全体です。今回は両者を区別して使います。

```lean

example {α : Type*} (A B : Set α) : B ∈ Set.powerset A ↔ B ⊆ A := by
  rfl

```

## 2. 集合は自身の冪集合に属する

集合は自身の冪集合に属する。定義と仮定の意味を確認しながら証明しましょう。

```lean

example {α : Type*} (A : Set α) : A ∈ Set.powerset A := by
  change A ⊆ A
  intro x hx
  exact hx

```

## 3. 対角集合への所属条件

対角集合は、自分の像に属するかどうかを反転して作ります。a は元、f a は部分集合、a ∈ f a は命題です。

```lean

example {α : Type*} (f : α → Set α) (a : α) : a ∈ TextII.cantorDiagonal f ↔ a ∉ f a := by
  rfl

```

## 4. 論理の準備：P と否定の同値から否定を得る

同値 P ↔ ¬ P を仮定して、その順方向だけを使って ¬ P を証明します。排中律は必要ありません。

```lean

example (P : Prop) (h : P ↔ ¬ P) : ¬ P := by
  intro hp
  have hn : ¬ P := h.mp hp
  exact hn hp

```

## 5. 命題とその否定は同値にならない

命題とその否定は同値にならない。定義と仮定の意味を確認しながら証明しましょう。

```lean

example (P : Prop) : ¬ (P ↔ ¬ P) := by
  intro h
  have hn : ¬ P := TextII.cantorNegOfIff P h
  have hp : P := h.mpr hn
  exact hn hp

```

## 6. 対角集合はどの像とも異なる

集合が異なることを示すには、一つの元の所属条件が異なるだけで十分です。ここでは入力 a 自身を使います。

```lean

example {α : Type*} (f : α → Set α) (a : α) : TextII.cantorDiagonal f ≠ f a := by
  intro h
  have hi : a ∈ TextII.cantorDiagonal f ↔ a ∉ f a := TextII.cantorMemDiagonal f a
  rw [← h] at hi
  exact TextII.cantorNotIffNot (a ∈ TextII.cantorDiagonal f) hi

```

## 7. 対角集合は写像の像に含まれない

対角集合は写像の像に含まれない。定義と仮定の意味を確認しながら証明しましょう。

```lean

example {α : Type*} (f : α → Set α) : TextII.cantorDiagonal f ∉ Set.range f := by
  intro h
  rcases h with ⟨a, ha⟩
  exact TextII.cantorDiagonalNe f a ha.symm

```

## 8. 定理21.1前半：冪集合への全射は存在しない

任意の型と任意の写像について証明します。有限性、無限性、非空性、排中律は仮定していません。

```lean

example {α : Type*} (f : α → Set α) : ¬ Function.Surjective f := by
  intro hf
  rcases hf (TextII.cantorDiagonal f) with ⟨d, hd⟩
  exact TextII.cantorDiagonalNe f d hd.symm

```

## 9. 自分自身は一元集合に属する

自分自身は一元集合に属する。定義と仮定の意味を確認しながら証明しましょう。

```lean

example {α : Type*} (a : α) : a ∈ TextII.cantorSingleton a := by
  change a ∈ ({a} : Set α)
  exact Set.mem_singleton_iff.mpr rfl

```

## 10. 一元集合への写像は単射

一元集合への写像は単射。定義と仮定の意味を確認しながら証明しましょう。

```lean

example {α : Type*} : Function.Injective (TextII.cantorSingleton (α := α)) := by
  intro a b h
  have ha : a ∈ TextII.cantorSingleton a := TextII.cantorSingletonMem a
  rw [h] at ha
  change a ∈ ({b} : Set α) at ha
  exact Set.mem_singleton_iff.mp ha

```

## 11. 冪集合の濃度は元の集合以上

冪集合の濃度は元の集合以上。定義と仮定の意味を確認しながら証明しましょう。

```lean

example (α : Type*) : TextII.SizeLE α (Set α) := by
  exact ⟨TextII.cantorSingletonEmbedding α⟩

```

## 12. 冪集合との全単射は存在しない

冪集合との全単射は存在しない。定義と仮定の意味を確認しながら証明しましょう。

```lean

example (α : Type*) : ¬ Nonempty (α ≃ Set α) := by
  intro h
  rcases h with ⟨e⟩
  exact TextII.cantorNoSurj e e.surjective

```

## 13. 定理21.1：Cantorの定理

濃度が真に小さいことは、単射の存在と全単射の不存在の二つを意味します。第18ワールドの SizeLT を再利用します。

```lean

example (α : Type*) : TextII.SizeLT α (Set α) := by
  constructor
  exact TextII.cantorSizeLE α
  exact TextII.cantorNoEquiv α

```

## 14. 空集合の冪集合は空ではない

空集合の冪集合は空ではない。定義と仮定の意味を確認しながら証明しましょう。

```lean

example : Nonempty (Set Empty) := by
  exact ⟨(∅ : Set Empty)⟩

```

## 15. 空集合の部分集合は空集合だけ

空集合と、空集合をただ一つの元として含む集合は異なります。Set Empty の元がすべて空集合と一致することを示します。

```lean

example (S : Set Empty) : S = ∅ := by
  apply Set.ext
  intro x
  cases x

```

## 16. 空集合にもCantorの定理が成立

空集合にもCantorの定理が成立。定義と仮定の意味を確認しながら証明しましょう。

```lean

example : TextII.SizeLT Empty (Set Empty) := by
  exact TextII.cantorStrict Empty

```

## 17. 三元集合の例：対角集合を計算

教科書の f(1) は 1 と 2 の集合、f(2) は空集合、f(3) は 1 と 3 の集合です。対角成分を反転すると 2 だけが残ります。

```lean

example : TextII.cantorDiagonal TextII.cantorThreeMap = ({TextII.CantorThree.two} : Set TextII.CantorThree) := by
  apply Set.ext
  intro x
  cases x <;> simp [TextII.cantorDiagonal, TextII.cantorThreeMap]

```

## 18. 三元集合の例：対角集合はどの像とも異なる

三元集合の例：対角集合はどの像とも異なる。定義と仮定の意味を確認しながら証明しましょう。

```lean

example (x : TextII.CantorThree) : TextII.cantorDiagonal TextII.cantorThreeMap ≠ TextII.cantorThreeMap x := by
  exact TextII.cantorDiagonalNe TextII.cantorThreeMap x

```

## 19. 冪集合をもう一度取ると濃度は増える

冪集合をもう一度取ると濃度は増える。定義と仮定の意味を確認しながら証明しましょう。

```lean

example (α : Type*) : TextII.SizeLT (Set α) (Set (Set α)) := by
  exact TextII.cantorStrict (Set α)

```

## 20. 冪集合の階層をさらに進める

冪集合の階層をさらに進める。定義と仮定の意味を確認しながら証明しましょう。

```lean

example (α : Type*) : TextII.SizeLT (Set (Set α)) (Set (Set (Set α))) := by
  exact TextII.cantorStrict (Set (Set α))

```

## 21. 濃度には最大のものがない

任意の型 α より濃度が真に大きい型が、同じ宇宙レベルに存在します。宇宙レベルと濃度は異なる概念です。

```lean

example (α : Type cantorU) : ∃ β : Type cantorU, TextII.SizeLT α β := by
  exact ⟨Set α, TextII.cantorStrict α⟩

```

## 22. 演習21.2(1)-A：二元集合から冪集合への単射

演習21.2(1)-A：二元集合から冪集合への単射。定義と仮定の意味を確認しながら証明しましょう。

```lean

example : Function.Injective (TextII.cantorSingleton (α := Bool)) := by
  exact TextII.cantorSingletonInj

```

## 23. 演習21.2(1)-B：Cantorの定理による証明

演習21.2(1)-B：Cantorの定理による証明。定義と仮定の意味を確認しながら証明しましょう。

```lean

example : ¬ Nonempty (Bool ≃ Set Bool) := by
  exact TextII.cantorNoEquiv Bool

```

## 24. 二元集合の要素数は2

二元集合の要素数は2。定義と仮定の意味を確認しながら証明しましょう。

```lean

example : Fintype.card Bool = 2 := by
  decide

```

## 25. 二元集合の冪集合の要素数は4

有限型の部分集合全体の個数は 2 の元の個数乗です。Fintype.card_set はこの公式を表します。

```lean

example : Fintype.card (Set Bool) = 4 := by
  norm_num [Fintype.card_set, TextII.cantorTwoCard]

```

## 26. 演習21.2(1)-C：要素数による全単射の不存在

ここではCantorの定理を使わず、有限集合の要素数を比較して同じ結論を得ます。

```lean

example : ¬ Nonempty (Bool ≃ Set Bool) := by
  intro h
  rcases h with ⟨e⟩
  have heq := Fintype.card_congr e
  have h2 := TextII.cantorTwoCard
  have h4 := TextII.cantorTwoPowerCard
  omega

```

## 27. 演習21.2(2)-A：対角集合を求める

false は自分の像に属し、true は自分の像に属しません。反転した対角集合は true だけを含みます。

```lean

example : TextII.cantorDiagonal TextII.cantorTwoMap = ({true} : Set Bool) := by
  apply Set.ext
  intro x
  cases x <;> simp [TextII.cantorDiagonal, TextII.cantorTwoMap]

```

## 28. 演習21.2(2)-B：二つの像と異なる

演習21.2(2)-B：二つの像と異なる。定義と仮定の意味を確認しながら証明しましょう。

```lean

example : TextII.cantorDiagonal TextII.cantorTwoMap ≠ TextII.cantorTwoMap false ∧ TextII.cantorDiagonal TextII.cantorTwoMap ≠ TextII.cantorTwoMap true := by
  constructor
  exact TextII.cantorDiagonalNe TextII.cantorTwoMap false
  exact TextII.cantorDiagonalNe TextII.cantorTwoMap true

```

## 29. 復号写像：原像がない場合

復号写像：原像がない場合。定義と仮定の意味を確認しながら証明しましょう。

```lean

example {α : Type*} (i : Set α → α) (x : α) (hx : ¬ ∃ S : Set α, i S = x) : TextII.cantorDecode i x = ∅ := by
  classical
  unfold TextII.cantorDecode
  rw [dif_neg hx]

```

## 30. 単射で符号化した集合を復元できる

単射なら符号 i S から元の集合 S が復元できます。Classical.choose は原像の存在証明から証人を選びます。

```lean

example {α : Type*} (i : Set α → α) (hi : Function.Injective i) (S : Set α) : TextII.cantorDecode i (i S) = S := by
  classical
  have hex : ∃ T : Set α, i T = i S := ⟨S, rfl⟩
  unfold TextII.cantorDecode
  rw [dif_pos hex]
  apply hi
  exact Classical.choose_spec hex

```

## 31. 復号写像は全射

復号写像は全射。定義と仮定の意味を確認しながら証明しましょう。

```lean

example {α : Type*} (i : Set α → α) (hi : Function.Injective i) : Function.Surjective (TextII.cantorDecode i) := by
  intro S
  exact ⟨i S, TextII.cantorDecodeEncode i hi S⟩

```

## 32. 発展：冪集合から元の集合への単射は存在しない

すべての部分集合を元として重複なく符号化できると、すべての部分集合を復号できる全射が存在してしまいます。これは普遍集合の不存在に対応する型理論上の補足です。

```lean

example {α : Type*} (i : Set α → α) : ¬ Function.Injective i := by
  intro hi
  have hs := TextII.cantorDecodeSurj i hi
  exact TextII.cantorNoSurj (TextII.cantorDecode i) hs

```

## 33. 総仕上げ：逆方向のEmbeddingも存在しない

総仕上げ：逆方向のEmbeddingも存在しない。定義と仮定の意味を確認しながら証明しましょう。

```lean

example (α : Type*) : ¬ TextII.SizeLE (Set α) α := by
  intro h
  rcases h with ⟨e⟩
  exact TextII.cantorNoReverseInj e e.injective

```

## 補足
Mathlib の Function.cantor_surjective でも全射の不存在を証明できますが、ゲームの模範解答では使用しません。公理依存性は Test/World21Supplement.lean で確認できます。
