# 第13ワールド：写像

Math215 第II巻 第13章（本文179〜183ページ）、第26回講座に対応。演習13.5・13.6を収録。

定義域と終域、グラフと一意存在、写像数、空写像、像、外延性、制限、合成を順に学ぶ。`funext` を導入。実数の定義は noncomputable。有限型の数え方には既存定理を使用する。グラフから写像を選択する一般構成は範囲外。

## 1. 平方写像の値

写像の型には定義域と終域が含まれます。squareMap は実数から実数への写像で、入力 x に x² を対応させます。

```lean
example : TextII.squareMap 3 = 9 := by
  unfold TextII.squareMap
  norm_num
```

定義を展開すれば、既習の等式の問題になります。

## 2. 異なる入力でも同じ値

一つの入力に一つの出力が対応しますが、異なる入力が同じ出力を持っても構いません。

```lean
example (x : ℝ) : TextII.squareMap (-x) = TextII.squareMap x := by
  unfold TextII.squareMap
  ring
```

写像の一意性は入力ごとの条件で、単射性とは異なります。

## 3. 写像のグラフの所属条件

graphOf f は第一成分 a と第二成分 f a が対応する順序対の集合です。第10ワールドの二項関係の具体例です。

```lean
example {α β : Type*} (f : α → β) (a : α) (b : β) : (a, b) ∈ TextII.graphOf f ↔ f a = b := by
  rfl
```

グラフに属することは出力が一致することです。

## 4. グラフでは出力がただ一つ存在する

一意存在 ∃! は証人・条件の成立・証人の一意性を要求します。異なる入力の出力を比較する命題ではありません。

```lean
example {α β : Type*} (f : α → β) (a : α) : ∃! b : β, (a, b) ∈ TextII.graphOf f := by
  refine ⟨f a, ?_, ?_⟩
  change f a = f a
  rfl
  intro b hb
  change f a = b at hb
  exact hb.symm
```

任意の入力 a に対応する出力は f a だけです。

## 5. 有限型の要素数

Fin n は0から n−1 までの n 個の元を持つ型です。Finset は有限集合を表し、Fintype は型全体が有限であることを表す仕組みです。

```lean
example : Fintype.card (Fin 3) = 3 := by
  simp only [Fintype.card_fin]
```

Fintype.card は有限型の要素数です。

## 6. 有限型間の写像の個数

入力 m 個それぞれに n 個の出力を独立に選べるので、写像は n^m 個です。今回は既存定理を使います。

```lean
example (m n : ℕ) : Fintype.card (Fin m → Fin n) = n ^ m := by
  simp only [Fintype.card_fun, Fintype.card_fin]
```

冪集合の数え方と同じ選択の原理です。

## 7. 二元集合間の写像は四つ

二つの入力の出力はそれぞれ0または1です。組合せは (0,0)、(0,1)、(1,0)、(1,1) の四つです。

```lean
example : Fintype.card (Fin 2 → Fin 2) = 4 := by
  exact TextII.finiteMapCard 2 2
```

具体的な場合にも一般定理を使えます。

## 8. 無限列を写像として表す

無限列は自然数から値の型への写像です。Leanの添字は0始まりです。alternating は偶数番目に0、奇数番目に1を返します。

```lean
example (n : ℕ) (h : n % 2 = 0) : TextII.alternating n = 0 := by
  unfold TextII.alternating
  simp [h]
```

添字 n に値を一つ対応させています。

## 9. 有限列を写像として表す

triple : Fin 3 → ℕ は列 (10,11,12) です。添字1は第二項を指します。

```lean
example : TextII.triple 1 = 11 := by
  unfold TextII.triple
  decide
```

長さ n の列は Fin n からの写像です。

## 10. 写像の外延性を使う

集合の外延性は所属条件を比較します。写像の外延性 funext は、同じ定義域・終域を持つ写像について各入力の値を比較します。

```lean
example {α β : Type*} (f g : α → β) (h : ∀ x, f x = g x) : f = g := by
  funext x
  exact h x
```

全ての入力で一致すれば写像は等しいです。

## 11. 空の定義域からの写像は一つ

定義域が空なら出力の選択肢はありません。Fin.elim0 は Fin 0 の元が存在しないことから任意の型の値を導きます。終域が空の場合も成立します。

```lean
example {β : Type*} : ∃! f : Fin 0 → β, True := by
  refine ⟨fun i => Fin.elim0 i, True.intro, ?_⟩
  intro g hg
  funext i
  exact Fin.elim0 i
```

空写像が存在することと、写像全体が空集合であることは異なります。

## 12. 像への所属を存在量化で読む

終域は型 β 全体ですが、像は実際に値として現れる元の集合です。

```lean
example {α β : Type*} (f : α → β) (y : β) : y ∈ Set.range f ↔ ∃ x, f x = y := by
  rfl
```

像に属することは、その値を与える入力が存在することです。

## 13. 平方写像の像は非負の実数全体

平方写像の終域は実数全体ですが、像は非負の実数全体です。二方向の包含に対応する証明をします。

```lean
example : Set.range TextII.squareMap = Set.Ici (0 : ℝ) := by
  apply Set.ext
  intro y
  change (∃ x : ℝ, x ^ 2 = y) ↔ 0 ≤ y
  constructor
  intro hy
  rcases hy with ⟨x, hx⟩
  have hnonneg : 0 ≤ x ^ 2 := sq_nonneg x
  rw [hx] at hnonneg
  exact hnonneg
  intro hy
  refine ⟨Real.sqrt y, ?_⟩
  exact Real.sq_sqrt hy
```

平方根という証人を選ぶことで、非負の実数は全て像に属すると分かります。

## 14. 終域を非負実数に変更する

squareToNonneg の終域 NonnegReal は非負性の証明を持つ部分型です。squareMap の終域は ℝ です。型が異なるので二つの写像をそのまま等号で比較できません。

```lean
example (x : ℝ) : (TextII.squareToNonneg x).val = TextII.squareMap x := by
  rfl
```

値の対応が同じでも、終域が異なれば別の写像です。

## 15. 式が異なっても等しい写像

実数の絶対値と平方の平方根は同じ値を返します。外延性により二つの写像の等号を示します。

```lean
example : (fun x : ℝ => |x|) = (fun x : ℝ => Real.sqrt (x ^ 2)) := by
  funext x
  exact (Real.sqrt_sq_eq_abs x).symm
```

写像の等号は式の見た目ではなく、各入力の値で決まります。

## 16. 写像の等号から値の等号へ

congrArg は等号の両辺に同じ関数を適用します。ここでは写像を受け取り入力 x における値を返す関数を使います。

```lean
example {α β : Type*} (f g : α → β) (h : f = g) (x : α) : f x = g x := by
  exact congrArg (fun k : α → β => k x) h
```

funext と反対方向の推論です。

## 17. 恒等写像

恒等写像 id は入力と出力が同じ写像です。

```lean
example {α : Type*} (x : α) : id x = x := by
  rfl
```

合成や逆写像の基本になります。

## 18. 部分型による写像の制限

制限は定義域を S の元からなる部分型に変更し、終域を維持します。x.val は元の型の値、x.property は所属証明です。

```lean
example {α β : Type*} (f : α → β) (S : Set α) (x : {x : α // x ∈ S}) : TextII.restrictTo f S x = f x.val := by
  rfl
```

制限後も残った入力への対応は同じです。

## 19. 部分集合の像の所属条件

range は定義域全体の像、image は部分集合の像です。

```lean
example {α β : Type*} (f : α → β) (S : Set α) (y : β) : y ∈ Set.image f S ↔ ∃ x ∈ S, f x = y := by
  rfl
```

部分集合の像では入力が S に属するという条件も必要です。

## 20. 制限した写像の像と部分集合の像

二つの集合の像の証人は数学的には同じ入力ですが、部分型では入力と所属証明を一つにまとめています。

```lean
example {α β : Type*} (f : α → β) (S : Set α) : Set.range (TextII.restrictTo f S) = Set.image f S := by
  apply Set.ext
  intro y
  change (∃ x : {x : α // x ∈ S}, f x.val = y) ↔ (∃ x ∈ S, f x = y)
  constructor
  intro h
  rcases h with ⟨x, hx⟩
  exact ⟨x.val, x.property, hx⟩
  intro h
  rcases h with ⟨x, hxS, hx⟩
  exact ⟨⟨x, hxS⟩, hx⟩
```

部分型による制限と部分集合の像の関係が証明できました。

## 21. 写像の合成の定義

g ∘ f は f を先に作用させ、その出力に g を作用させます。f の終域と g の定義域が一致しています。

```lean
example {α β γ : Type*} (f : α → β) (g : β → γ) (x : α) : (g ∘ f) x = g (f x) := by
  rfl
```

合成記号の左右と作用順序を区別します。

## 22. 足してから二乗する

addOne は実数に1を足す写像です。まず1を足し、次に平方を取ります。

```lean
example (x : ℝ) : (TextII.squareMap ∘ TextII.addOne) x = (x + 1) ^ 2 := by
  rfl
```

合成の値は (x+1)² です。

## 23. 二乗してから足す

まず二乗し、次に1を足します。

```lean
example (x : ℝ) : (TextII.addOne ∘ TextII.squareMap) x = x ^ 2 + 1 := by
  rfl
```

順序を変えると式が変わります。

## 24. 合成は一般に可換でない

写像が異なることを示すには、値が異なる入力を一つ選べば十分です。

```lean
example : TextII.squareMap ∘ TextII.addOne ≠ TextII.addOne ∘ TextII.squareMap := by
  intro h
  have hval := congrArg (fun k : ℝ → ℝ => k 1) h
  change ((1 : ℝ) + 1) ^ 2 = 1 ^ 2 + 1 at hval
  norm_num at hval
```

合成は一般に可換ではありません。

## 25. 合成の結合律

括弧の付け方を変えても作用順序 f、g、h は変わりません。定義上 rfl でも証明できますが、ここでは数学的証明に沿います。

```lean
example {α β γ δ : Type*} (f : α → β) (g : β → γ) (h : γ → δ) : h ∘ (g ∘ f) = (h ∘ g) ∘ f := by
  funext x
  change h (g (f x)) = h (g (f x))
  rfl
```

結合律と可換律は異なる性質です。

## 26. 恒等写像との合成：左

終域の恒等写像を f の後に作用させます。

```lean
example {α β : Type*} (f : α → β) : id ∘ f = f := by
  funext x
  rfl
```

元の写像と等しいです。

## 27. 恒等写像との合成：右

定義域の恒等写像を f の前に作用させます。

```lean
example {α β : Type*} (f : α → β) : f ∘ id = f := by
  funext x
  rfl
```

逆写像を学ぶための準備です。

## 28. 演習13.5-A：元の写像の像

f(x)=x²−1 の像を求めます。平方の非負性と、y+1 の平方根を証人に選ぶことが核心です。

```lean
example : Set.range TextII.shiftedSquare = Set.Ici (-1 : ℝ) := by
  apply Set.ext
  intro y
  change (∃ x : ℝ, x ^ 2 - 1 = y) ↔ -1 ≤ y
  constructor
  intro hy
  rcases hy with ⟨x, hx⟩
  have hn : 0 ≤ x ^ 2 := sq_nonneg x
  linarith
  intro hy
  have hnonneg : 0 ≤ y + 1 := by linarith
  refine ⟨Real.sqrt (y + 1), ?_⟩
  rw [Real.sq_sqrt hnonneg]
  ring
```

像は −1 以上の実数全体です。

## 29. 演習13.5-B：制限した写像の像

定義域を非負実数に制限しても終域は実数です。内側の山括弧は部分型、外側は存在命題の証明を作ります。

```lean
example : Set.range TextII.shiftedRestricted = Set.Ici (-1 : ℝ) := by
  apply Set.ext
  intro y
  change (∃ x : TextII.NonnegReal, x.val ^ 2 - 1 = y) ↔ -1 ≤ y
  constructor
  intro hy
  rcases hy with ⟨x, hx⟩
  have hn : 0 ≤ x.val ^ 2 := sq_nonneg x.val
  linarith
  intro hy
  have hnonneg : 0 ≤ y + 1 := by linarith
  refine ⟨⟨Real.sqrt (y + 1), Real.sqrt_nonneg _⟩, ?_⟩
  change (Real.sqrt (y + 1)) ^ 2 - 1 = y
  rw [Real.sq_sqrt hnonneg]
  ring
```

制限前と同じ像です。

## 30. 演習13.5-C：異なる入力が同じ値を取る

異なる二つの実数が同じ値を取る例を構成します。

```lean
example : ∃ a b : ℝ, a ≠ b ∧ TextII.shiftedSquare a = TextII.shiftedSquare b := by
  refine ⟨1, -1, ?_, ?_⟩
  norm_num
  unfold TextII.shiftedSquare
  norm_num
```

次回の単射性の否定に対応します。

## 31. 演習13.5-D：制限後は値の一致から入力の一致

一般には平方の等号から元の等号は従いません。ここでは入力が非負であることを使います。

```lean
example (a b : TextII.NonnegReal) (h : TextII.shiftedRestricted a = TextII.shiftedRestricted b) : a = b := by
  change a.val ^ 2 - 1 = b.val ^ 2 - 1 at h
  have hs : a.val ^ 2 = b.val ^ 2 := by linarith
  have hroot := congrArg Real.sqrt hs
  rw [Real.sqrt_sq a.property, Real.sqrt_sq b.property] at hroot
  apply Subtype.ext
  exact hroot
```

次回の単射性につながります。

## 32. 演習13.6-A：二倍してから足す

f(x)=2x、g(x)=x+1 とします。まず f、次に g を適用します。

```lean
example : TextII.addOne ∘ TextII.doubleMap = (fun x : ℝ => 2 * x + 1) := by
  funext x
  rfl
```

g ∘ f の式は 2x+1 です。

## 33. 演習13.6-B：足してから二倍する

今度は g、次に f を作用させます。

```lean
example : TextII.doubleMap ∘ TextII.addOne = (fun x : ℝ => 2 * x + 2) := by
  funext x
  change 2 * (x + 1) = 2 * x + 2
  ring
```

f ∘ g の式は 2x+2 です。

## 34. 演習13.6-C：二つの合成写像は異なる

全ての入力で一致することと、一つの反例があることを使い分けます。

```lean
example : TextII.addOne ∘ TextII.doubleMap ≠ TextII.doubleMap ∘ TextII.addOne := by
  intro h
  have hv := congrArg (fun k : ℝ → ℝ => k 0) h
  change 2 * (0 : ℝ) + 1 = 2 * (0 + 1) at hv
  norm_num at hv
```

写像の章の総仕上げです。次は単射・全射・全単射を学びます。

