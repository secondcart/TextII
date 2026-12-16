# 第6ワールド：集合と要素

Math215 第II巻第6章（講座第19回、本文149〜151ページ）に対応。教科書なしでも学べるように説明を収録。

**型に注意：** `Set α` は `α → Prop`。`x ∈ A` は元と集合、`A ⊆ B` は二つの集合の関係。型エラーは偽の命題ではない。

`TextII.Obj` は特定の例のための符号であり、一般の集合論や ZFC ではない。`Obj.single` と `Set Obj` の一点集合は区別する。

## 問題と模範解答

### 1. 列挙した集合への所属

集合は要素の集まりです。Set ℤ は整数を元とする集合の型です。1 が 1, 2, 3 からなる集合に属することを、選言と等号の証明に帰着させます。

```lean
example : (1 : ℤ) ∈ ({1, 2, 3} : Set ℤ) := by
  change (1 : ℤ) = 1 ∨ 1 = 2 ∨ 1 = 3
  left
  rfl
```

集合への所属は命題です。列挙した集合への所属は選言で表現できます。短い別解は `simp` です。

### 2. 列挙した集合への非所属

4 はどの要素とも等しくありません。非所属は所属の否定です。選言の三つの場合をそれぞれ否定します。

```lean
example : (4 : ℤ) ∉ ({1, 2, 3} : Set ℤ) := by
  change ¬ ((4 : ℤ) = 1 ∨ 4 = 2 ∨ 4 = 3)
  intro h
  rcases h with h1 | h2 | h3
  norm_num at h1
  norm_num at h2
  norm_num at h3
```

非所属を示すには、所属を仮定して False を導けばよいのです。

### 3. 条件で定めた集合への所属

Set α は定義上 α → Prop です。TextII.squareBelowFour は平方が4未満の実数全体を表します。要素を列挙しなくても集合を定義できます。

```lean
example : (1 : ℝ) ∈ TextII.squareBelowFour := by
  change (1 : ℝ) ^ 2 < 4
  norm_num
```

集合の所属条件は命題関数を具体化した命題です。`change` は定義上同じ式に書き換えます。

### 4. 所属の仮定から条件を取り出す

今度は所属が仮定にあります。`change ... at` は目標ではなく指定した仮定の表現を変えます。

```lean
example (x : ℝ) (hx : x ∈ TextII.squareBelowFour) : x ^ 2 < 4 := by
  change x ^ 2 < 4 at hx
  exact hx
```

`change` はゴール、`change ... at` は指定した仮定に作用します。

### 5. 外延性：要素の順序は関係ない

集合の等号は要素が一致することを意味します。`ext x` は任意の整数 x の所属条件が同値であるというゴールに変えます。選言は右結合です。

```lean
example : ({1, 2, 3} : Set ℤ) = {3, 2, 1} := by
  ext x
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  intro h
  rcases h with h1 | h2 | h3
  exact Or.inr (Or.inr h1)
  exact Or.inr (Or.inl h2)
  exact Or.inl h3
  intro h
  rcases h with h3 | h2 | h1
  exact Or.inr (Or.inr h3)
  exact Or.inr (Or.inl h2)
  exact Or.inl h1
```

順序を入れ替えても所属条件は同値です。`Or.inl` は左の証明から選言を、`Or.inr` は右の証明から選言を構成します。

### 6. 外延性：重複しても同じ集合

同じ要素が複数回記述されても集合は変わりません。前問で学んだ外延性と、同じ命題を二度選言しても意味が変わらないことを使います。

```lean
example : ({1, 1, 2, 3} : Set ℤ) = {1, 2, 3} := by
  ext x
  change (x = 1 ∨ x = 1 ∨ x = 2 ∨ x = 3) ↔ (x = 1 ∨ x = 2 ∨ x = 3)
  simp only [← or_assoc, or_self]
```

集合における重複は、所属条件の選言の重複に対応します。

### 7. 部分集合の定義

部分集合は制限付き全称量化です。Lean の包含では対象 x は暗黙引数ですが、右辺では明示引数です。

```lean
example {α : Type*} (A B : Set α) : (A ⊆ B) ↔ (∀ x : α, x ∈ A → x ∈ B) := by
  constructor
  intro h
  intro x hx
  exact h hx
  intro h
  intro x hx
  exact h x hx
```

包含は、左の集合の任意の元が右にも属するという含意です。

### 8. 一点集合の包含と subst

一点集合の元は、その唯一の要素に等しいです。`subst` は等号を利用して変数を置換し、関連する仮定も整理します。

```lean
example : ({1} : Set ℤ) ⊆ {1, 2} := by
  intro x hx
  have heq : x = 1 := Set.mem_singleton_iff.mp hx
  subst x
  simp
```

一点集合への所属を等号に直してから置き換えると、具体的な所属の問題になります。

### 9. 部分集合の推移性

A の任意の元は B に属し、B の任意の元は C に属します。前ワールドの前件肯定を二回使います。

```lean
example {α : Type*} (A B C : Set α) (hAB : A ⊆ B) (hBC : B ⊆ C) : A ⊆ C := by
  intro x hx
  have hxB : x ∈ B := hAB hx
  apply hBC
  exact hxB
```

包含の推移性は含意の連鎖です。`have` で中間の事実を明示しました。

### 10. 命題6.2：等号と双方向の包含

集合の等号を二つの包含関係に帰着させる重要命題です。順方向は等しい集合を置き換え、逆方向は外延性を利用します。

```lean
example {α : Type*} (A B : Set α) : A = B ↔ A ⊆ B ∧ B ⊆ A := by
  constructor
  intro h
  subst B
  constructor
  intro x hx
  exact hx
  intro x hx
  exact hx
  intro h
  rcases h with ⟨hAB, hBA⟩
  ext x
  constructor
  intro hx
  exact hAB hx
  intro hx
  exact hBA hx
```

集合の等号は、すべての元について所属の同値を示すことで証明できます。この定理は後で再利用します。

### 11. 双方向の包含から等号を得る

前問で証明した内容は Mathlib にも Set.Subset.antisymm として用意されています。一般の定理を使う練習です。

```lean
example {α : Type*} (A B : Set α) (hAB : A ⊆ B) (hBA : B ⊆ A) : A = B := by
  exact Set.Subset.antisymm hAB hBA
```

この定理は集合の包含の反対称性を表します。前問の外延性による証明と同じ数学的な根拠です。

### 12. 平方の条件と開区間の一致

平方が4未満の実数全体が開区間 (-2, 2) に一致することを証明します。集合の部分は外延性、残りは実数の不等式です。平方の非負性と積の正性を使います。

```lean
example : TextII.squareBelowFour = Set.Ioo (-2 : ℝ) 2 := by
  ext x
  change x ^ 2 < 4 ↔ -2 < x ∧ x < 2
  constructor
  intro hx
  constructor
  by_contra hn
  have h : x ≤ -2 := le_of_not_gt hn
  nlinarith [sq_nonneg (x + 2)]
  by_contra hn
  have h : 2 ≤ x := le_of_not_gt hn
  nlinarith [sq_nonneg (x - 2)]
  intro h
  rcases h with ⟨hl, hr⟩
  nlinarith [mul_pos (sub_pos.mpr hr) (sub_pos.mpr hl)]
```

集合の外延性により不等式の同値へ帰着できました。両端の ±2 は平方が4なので含まれません。講座の積による証明を、ゲームでは一部平方の非負性に置き換えています。

### 13. 空集合は任意の集合の部分集合

空集合には元がないので、包含の反例は存在しません。定義から証明します。

```lean
example {α : Type*} (A : Set α) : (∅ : Set α) ⊆ A := by
  intro x hx
  change False at hx
  exact False.elim hx
```

空集合の元を作ったわけではありません。所属を仮定すると矛盾するため、含意が成立します。

### 14. 空集合の一意性

E と F がともに元を持たないと仮定します。空集合の存在自体ではなく、同じ型の元からなる空集合の一意性を証明します。命題6.2を再利用します。

```lean
example {α : Type*} (E F : Set α) (hE : ∀ x : α, x ∉ E) (hF : ∀ x : α, x ∉ F) : E = F := by
  apply (TextII.eqIffSubsetBoth E F).mpr
  constructor
  intro x hx
  exact False.elim (hE x hx)
  intro x hx
  exact False.elim (hF x hx)
```

双方向の包含を証明したので集合が一致します。第3ワールドの .mpr と第4ワールドの空集合の量化がつながります。

### 15. 集合を要素とする集合

整数を元とする集合 Set ℤ と、集合を元とする Set (Set ℤ) は別の型です。左辺は Set ℤ なので右辺の元になれます。

```lean
example : ({1} : Set ℤ) ∈ ({{1}} : Set (Set ℤ)) := by
  simp
```

型が一致しているので、この所属は正しく命題を構成します。整数の集合 A に対して Set ℤ 型の一点集合を A の元として書くと型エラーになります。型エラーと偽は異なります。

### 16. 混合集合：数の符号の所属

教科書の C は数1と一点集合(1)を元に持ちます。Lean では元の型を統一するため、数・一点集合・空集合の符号を TextII.Obj という型にまとめます。mixedC は num 1 と single (num 1) の集合です。一般の集合論の実装ではありません。

```lean
example : TextII.Obj.num 1 ∈ TextII.mixedC := by
  simp [TextII.mixedC]
```

num 1 は整数1を表す符号で、mixedC の元です。

### 17. 混合集合：一点集合の符号の所属

Obj.single (Obj.num 1) は一点集合の符号です。実際の Set Obj 型の一点集合とは別の対象です。

```lean
example : TextII.Obj.single (TextII.Obj.num 1) ∈ TextII.mixedC := by
  simp [TextII.mixedC]
```

数の符号と集合の符号を同じ Obj 型の元として扱えます。

### 18. 混合集合：二重の一点集合は元ではない

二重の一点集合の符号は mixedC の二つの元のどちらとも異なります。Obj の異なるコンストラクタは等しくなく、single の等号は中身の等号に帰着します。

```lean
example : TextII.Obj.single (TextII.Obj.single (TextII.Obj.num 1)) ∉ TextII.mixedC := by
  simp [TextII.mixedC]
```

二重の一点集合の符号は元ではありません。一方、single (num 1) を唯一の元とする実際の一点集合は mixedC の部分集合です。

### 19. 混合集合：二重の一点集合に対応する部分集合

前問と対になります。ここで左辺は Obj の符号そのものではなく、その符号を唯一の元とする Set Obj です。包含は元の所属を示すことです。

```lean
example : ({TextII.Obj.single (TextII.Obj.num 1)} : Set TextII.Obj) ⊆ TextII.mixedC := by
  intro x hx
  rw [Set.mem_singleton_iff] at hx
  subst x
  simp [TextII.mixedC]
```

教科書の二重の一点集合は C の部分集合ですが元ではない、という違いを二つの形式化で確認しました。

### 20. 演習6.3(1)：数の所属

教科書の A は数1と2の集合です。mixedA はこの二つの数の符号からなる集合です。まず元の命題の真偽を考えてから証明してください。

```lean
example : TextII.Obj.num 1 ∈ TextII.mixedA := by
  simp [TextII.mixedA]
```

1 は A の元です。

### 21. 演習6.3(2)：一点集合は元ではない

A の元は数の符号だけです。一点集合の符号は num コンストラクタで作られた対象と異なります。

```lean
example : TextII.Obj.single (TextII.Obj.num 1) ∉ TextII.mixedA := by
  simp [TextII.mixedA]
```

一点集合は A の元ではありません。符号化によって型エラーではなく偽の所属命題として扱えます。

### 22. 演習6.3(3)：一点集合は部分集合

一点集合は A の元ではありませんが、その唯一の元である数1は A の元です。所属と包含を区別します。

```lean
example : ({TextII.Obj.num 1} : Set TextII.Obj) ⊆ TextII.mixedA := by
  intro x hx
  rw [Set.mem_singleton_iff] at hx
  subst x
  simp [TextII.mixedA]
```

一点集合は A の部分集合です。左辺は Set Obj 型です。

### 23. 演習6.3(4)：空集合の包含

空集合はどの集合にも含まれます。先ほど証明した一般の定理を具体的な集合に適用します。

```lean
example : (∅ : Set TextII.Obj) ⊆ TextII.mixedA := by
  exact TextII.emptySubset TextII.mixedA
```

空集合は A の部分集合です。空集合が A の元であるという意味ではありません。

### 24. 演習6.3(5)：空集合は元ではない

空集合の符号は A の二つの元のどちらでもありません。前問の包含とは異なる命題です。

```lean
example : TextII.Obj.empty ∉ TextII.mixedA := by
  simp [TextII.mixedA]
```

空集合は A の部分集合ですが元ではありません。今回の五つの演習は、真・偽・真・真・偽です。

## 確認問題（紙で考える）

1. Set ℤ の意味は何か。Set α は何に定義上等しいか。
2. x ∈ A と A ⊆ B の左右の型は何か。
3. ext x の後のゴールは何か。
4. 空集合が任意の集合の部分集合である理由は何か。
5. A : Set ℤ に対する一点集合の所属は偽か、それとも型エラーか。
6. C = {1, {1}} のとき、{{1}} は C の元か部分集合か。

解答：1. 整数を元とする集合、α → Prop。2. α と Set α、Set α と Set α。3. x ∈ A ↔ x ∈ B。4. 空集合への所属が矛盾するため。5. 型エラー。6. 元ではなく部分集合。

## 次回

集合演算。和集合・共通部分・差集合・補集合を論理記号で表す。
