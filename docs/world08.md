# 第8ワールド：集合族と添字

第21回・Math215 第II巻第8章（本文156〜159ページ）対応。添字付き和集合は存在量化、共通部分は全称量化。

## 問題と模範解答

### 1. 集合族：実数を添字とする一点集合

集合族は添字 i に集合 A i を対応させる関数です。singletonFamily t は実数 t だけを含みます。添字と元の型は一般には異なります。

```lean
example : (2 : ℝ) ∈ TextII.singletonFamily 2 := by
  change (2 : ℝ) ∈ ({2} : Set ℝ)
  exact Set.mem_singleton_iff.mpr rfl
```

集合族は関数であり、異なる添字に同じ集合を対応させても構いません。

### 2. 添字付き和集合の所属条件

A : ι → Set α は添字の型 ι から集合への関数です。x は α の元、i は ι の元です。和集合への所属は、少なくとも一つの添字が存在することです。

```lean
example {α ι : Type*} (A : ι → Set α) (x : α) : x ∈ (⋃ i, A i) ↔ ∃ i, x ∈ A i := by
  exact Set.mem_iUnion
```

二項の和集合の選言が、任意個の場合は存在量化になります。

### 3. 添字付き共通部分の所属条件

共通部分の元はすべての添字に対応する集合に属します。二項の連言を全称量化へ一般化したものです。

```lean
example {α ι : Type*} (A : ι → Set α) (x : α) : x ∈ (⋂ i, A i) ↔ ∀ i, x ∈ A i := by
  exact Set.mem_iInter
```

添字付き集合演算では rfl に頼らず、所属条件を変換する定理を使います。

### 4. 和集合への所属：添字を選ぶ

既に x ∈ A j が分かっています。存在量化の証人として j を使いましょう。

```lean
example {α ι : Type*} (A : ι → Set α) (x : α) (j : ι) (hj : x ∈ A j) : x ∈ (⋃ i, A i) := by
  rw [Set.mem_iUnion]
  exact ⟨j, hj⟩
```

一つの添字を与えれば和集合への所属が示せます。

### 5. 和集合の所属から添字を取り出す

和集合への所属が仮定にあります。rw を仮定に適用する練習です。

```lean
example {α ι : Type*} (A : ι → Set α) (x : α) (hx : x ∈ (⋃ i, A i)) : ∃ j : ι, x ∈ A j := by
  rw [Set.mem_iUnion] at hx
  rcases hx with ⟨j, hj⟩
  exact ⟨j, hj⟩
```

取り出した添字は任意に選んだのではなく、存在の仮定に基づく証人です。

### 6. 共通部分への所属：任意の添字

一つの添字だけでは足りません。任意の添字に対する所属条件を示します。

```lean
example {α ι : Type*} (A : ι → Set α) (x : α) (h : ∀ i, x ∈ A i) : x ∈ (⋂ i, A i) := by
  rw [Set.mem_iInter]
  intro i
  exact h i
```

全称量化の導入と適用が、共通部分の証明につながります。

### 7. 共通部分の所属を特定の添字に適用する

すべての集合に属しているので、指定された j に対応する集合にも属します。

```lean
example {α ι : Type*} (A : ι → Set α) (x : α) (j : ι) (hx : x ∈ (⋂ i, A i)) : x ∈ A j := by
  rw [Set.mem_iInter] at hx
  exact hx j
```

共通部分への所属から必要な添字の条件を取り出せます。

### 8. 各集合は和集合に含まれる

包含の定義から、A j の任意の元が和集合に属することを示します。

```lean
example {α ι : Type*} (A : ι → Set α) (j : ι) : A j ⊆ (⋃ i, A i) := by
  intro x hx
  rw [Set.mem_iUnion]
  exact ⟨j, hx⟩
```

添字 j が与えられていれば常にこの包含が成立します。

### 9. 共通部分は各集合に含まれる

前問とは逆向きの包含です。共通部分の任意の元を取ります。

```lean
example {α ι : Type*} (A : ι → Set α) (j : ι) : (⋂ i, A i) ⊆ A j := by
  intro x hx
  rw [Set.mem_iInter] at hx
  exact hx j
```

共通部分 ⊆ A j ⊆ 和集合です。ただし j が存在する場合の主張です。

### 10. 空の添字型：和集合は空集合

[IsEmpty ι] は添字が存在しないことを表します。IsEmpty.false i は仮に添字 i があれば矛盾を導きます。空の和集合には所属の証人がありません。

```lean
example {α ι : Type*} [IsEmpty ι] (A : ι → Set α) : (⋃ i, A i) = ∅ := by
  ext x
  rw [Set.mem_iUnion]
  change (∃ i, x ∈ A i) ↔ False
  constructor
  intro h
  rcases h with ⟨i, hi⟩
  exact IsEmpty.false i
  intro hf
  exact False.elim hf
```

空の和集合は空集合です。所属条件 hi の内容を調べる必要はありません。

### 11. 空の添字型：共通部分は全体集合

空の共通部分は空集合ではなく型全体です。満たすべき所属条件が一つもないため、任意の元が属します。

```lean
example {α ι : Type*} [IsEmpty ι] (A : ι → Set α) : (⋂ i, A i) = Set.univ := by
  ext x
  rw [Set.mem_iInter]
  change (∀ i, x ∈ A i) ↔ True
  constructor
  intro h
  exact True.intro
  intro h
  intro i
  exact False.elim (IsEmpty.false i)
```

全称命題は反例が存在しないため成立します。Leanでは型全体が基準です。

### 12. 全体集合 U を明示した空の和集合

relUnion U A は U に属し、かつある添字の集合に属する元を集めます。教科書の全体集合を定義の中に保持します。

```lean
example {α ι : Type*} [IsEmpty ι] (U : Set α) (A : ι → Set α) : TextII.relUnion U A = ∅ := by
  ext x
  change (x ∈ U ∧ ∃ i, x ∈ A i) ↔ False
  constructor
  intro h
  rcases h with ⟨hu, i, hi⟩
  exact IsEmpty.false i
  intro hf
  exact False.elim hf
```

U が何であっても、空の和集合は空集合です。

### 13. 全体集合 U を明示した空の共通部分

relInter U A は U への所属と、すべての添字への所属を要求します。添字が空の場合にも U への条件は消えません。

```lean
example {α ι : Type*} [IsEmpty ι] (U : Set α) (A : ι → Set α) : TextII.relInter U A = U := by
  ext x
  change (x ∈ U ∧ ∀ i, x ∈ A i) ↔ x ∈ U
  constructor
  intro h
  exact h.1
  intro hu
  refine ⟨hu, ?_⟩
  intro i
  exact False.elim (IsEmpty.false i)
```

空の共通部分は固定した全体集合 U です。U が型全体の場合は Set.univ になります。

### 14. Archimedes性：実数より大きい自然数

実数 x より大きな自然数が存在します。教科書と同様に今回はArchimedes性を既知として使い、証明は実数論に譲ります。(n : ℝ) は自然数を実数へ型変換したものです。

```lean
example (x : ℝ) : ∃ n : ℕ, x < (n : ℝ) := by
  exact exists_nat_gt x
```

自然数は実数全体を上から抑えることができません。

### 15. 正の自然数に関するArchimedes性

教科書の自然数は1から始まります。PositiveIndex は第4ワールドの PosNat と同じ部分型です。exists_nat_gt から得た自然数 k を k+1 にして正性を保証します。

```lean
example (x : ℝ) : ∃ n : TextII.PositiveIndex, x < (n.val : ℝ) := by
  rcases exists_nat_gt x with ⟨k, hk⟩
  have hpos : 0 < k + 1 := Nat.zero_lt_succ k
  refine ⟨⟨k + 1, hpos⟩, ?_⟩
  change x < ((k + 1 : ℕ) : ℝ)
  rw [Nat.cast_succ]
  linarith
```

部分型の値とその正性の証明を組み合わせました。講座の push_cast に対応する型変換を明示的な定理で行いました。

### 16. 正の添字を実数として扱う

n.property は自然数としての 0 < n.val の証明です。型変換後の正性は Nat.cast_pos から得られます。

```lean
example (n : TextII.PositiveIndex) : 0 < (n.val : ℝ) := by
  exact Nat.cast_pos.mpr n.property
```

講座の exact_mod_cast に対応する証明です。分母が正であることを明示する準備になります。

### 17. 半径 1/n は正である

radius n は実数としての 1/n です。n は正の自然数なので、分母は0になりません。正の数同士の商は正です。

```lean
example (n : TextII.PositiveIndex) : 0 < TextII.radius n := by
  change 0 < 1 / (n.val : ℝ)
  have hn : 0 < (n.val : ℝ) := TextII.indexCastPos n
  apply div_pos
  norm_num
  exact hn
```

正の分母を使う後の証明に備え、半径の正性を定理にしました。

### 18. 任意の正の実数より小さい 1/n を選ぶ

1/r より大きい正の自然数 n を選びます。正の分母を払うと 1 < n*r になり、これを 1/n < r に戻します。分母の正性を忘れないでください。

```lean
example (r : ℝ) (hr : 0 < r) : ∃ n : TextII.PositiveIndex, TextII.radius n < r := by
  rcases TextII.existsPositiveIndexGt (1 / r) with ⟨n, hn⟩
  have hnpos : 0 < (n.val : ℝ) := TextII.indexCastPos n
  have hmul : 1 < (n.val : ℝ) * r := (div_lt_iff₀ hr).mp hn
  refine ⟨n, ?_⟩
  change 1 / (n.val : ℝ) < r
  apply (div_lt_iff₀ hnpos).mpr
  rw [mul_comm r (n.val : ℝ)]
  exact hmul
```

正の実数のどんな小さな幅に対しても、それより小さい 1/n を選べます。

### 19. 例8.1前半：原点を中心とする開区間の共通部分

A_n = (-1/n,1/n) の無限個の共通部分は {0} です。x ≠ 0 なら |x| より小さい半径を選べることを使います。逆方向ではすべての半径が正であることを使います。

```lean
example : (⋂ n, TextII.centeredOpen n) = ({0} : Set ℝ) := by
  ext x
  rw [Set.mem_iInter, Set.mem_singleton_iff]
  constructor
  intro hall
  by_contra hne
  have hp : 0 < |x| := abs_pos.mpr hne
  rcases TextII.existsRadiusLt |x| hp with ⟨n, hn⟩
  have hx := hall n
  change -TextII.radius n < x ∧ x < TextII.radius n at hx
  have habs : |x| < TextII.radius n := abs_lt.mpr hx
  linarith
  intro hx
  subst x
  intro n
  change -TextII.radius n < 0 ∧ 0 < TextII.radius n
  have hp := TextII.radiusPos n
  constructor
  linarith
  exact hp
```

有限個の共通部分が開区間でも、無限個の共通部分は一点集合になることがあります。

### 20. 例8.1後半：正の開区間の共通部分は空

B_n = (0,1/n) はそれぞれ空ではありませんが、共通部分は空です。0 は最初からどの区間にも属しません。正の x に対して x より小さい半径を選ぶと矛盾します。

```lean
example : (⋂ n, TextII.positiveOpen n) = (∅ : Set ℝ) := by
  ext x
  rw [Set.mem_iInter]
  change (∀ n, x ∈ TextII.positiveOpen n) ↔ False
  constructor
  intro hall
  rcases TextII.existsPositiveIndexGt 0 with ⟨k, hk⟩
  have h1 := hall k
  change 0 < x ∧ x < TextII.radius k at h1
  rcases TextII.existsRadiusLt x h1.1 with ⟨n, hn⟩
  have hx := hall n
  change 0 < x ∧ x < TextII.radius n at hx
  linarith [hx.2]
  intro hf
  exact False.elim hf
```

共通部分は縮んでいく先の点ではなく、すべての集合に実際に属する元を集めたものです。

### 21. 無限個のDe Morgan：和集合の補集合

定理8.2の第一式を型全体に対する補集合で示します。存在量化の否定は全称量化に変わります。

```lean
example {α ι : Type*} (A : ι → Set α) : (⋃ i, A i)ᶜ = ⋂ i, (A i)ᶜ := by
  ext x
  change (¬ (x ∈ (⋃ i, A i))) ↔ x ∈ (⋂ i, (A i)ᶜ)
  rw [Set.mem_iUnion, Set.mem_iInter]
  change (¬ (∃ i, x ∈ A i)) ↔ ∀ i, x ∉ A i
  constructor
  intro h
  intro i hi
  exact h ⟨i, hi⟩
  intro h hex
  rcases hex with ⟨i, hi⟩
  exact h i hi
```

この論理的な変形は一般の排中律を必要としません。

### 22. 無限個のDe Morgan：共通部分の補集合

定理8.2の第二式。全称量化の否定から反例の存在を得ます。第4ワールドの TextII.notAll を再利用します。一般の全称量化の否定から反例を得る方向は古典論理に依存します。

```lean
example {α ι : Type*} (A : ι → Set α) : (⋂ i, A i)ᶜ = ⋃ i, (A i)ᶜ := by
  ext x
  change (¬ (x ∈ (⋂ i, A i))) ↔ x ∈ (⋃ i, (A i)ᶜ)
  rw [Set.mem_iInter, Set.mem_iUnion]
  change (¬ (∀ i, x ∈ A i)) ↔ ∃ i, x ∉ A i
  exact TextII.notAll (fun i => x ∈ A i)
```

集合版のDe Morganの法則は量化記号の否定に帰着されます。

### 23. 全体集合 U に関するDe Morgan：第一式

教科書の任意の全体集合 U を明示します。両辺に U への所属を残します。relUnion と relInter が U への所属を要求するので、各 A i ⊆ U を追加仮定にする必要はありません。

```lean
example {α ι : Type*} (U : Set α) (A : ι → Set α) : U \ TextII.relUnion U A = TextII.relInter U (fun i => U \ A i) := by
  ext x
  change (x ∈ U ∧ ¬ (x ∈ U ∧ ∃ i, x ∈ A i)) ↔ (x ∈ U ∧ ∀ i, x ∈ U ∧ x ∉ A i)
  constructor
  intro h
  rcases h with ⟨hu, hn⟩
  refine ⟨hu, ?_⟩
  intro i
  refine ⟨hu, ?_⟩
  intro hi
  exact hn ⟨hu, ⟨i, hi⟩⟩
  intro h
  rcases h with ⟨hu, hall⟩
  refine ⟨hu, ?_⟩
  intro hex
  rcases hex with ⟨_, i, hi⟩
  exact (hall i).2 hi
```

空の添字型の場合にも U への所属が保持されるため成立します。

### 24. 全体集合 U に関するDe Morgan：第二式

第一式と同様に全体集合 U を保持します。順方向では「すべての A i に属するわけではない」ことから反例の添字を得ます。

```lean
example {α ι : Type*} (U : Set α) (A : ι → Set α) : U \ TextII.relInter U A = TextII.relUnion U (fun i => U \ A i) := by
  ext x
  change (x ∈ U ∧ ¬ (x ∈ U ∧ ∀ i, x ∈ A i)) ↔ (x ∈ U ∧ ∃ i, x ∈ U ∧ x ∉ A i)
  constructor
  intro h
  rcases h with ⟨hu, hn⟩
  refine ⟨hu, ?_⟩
  have hbad : ¬ (∀ i, x ∈ A i) := fun hall => hn ⟨hu, hall⟩
  rcases (TextII.notAll (fun i => x ∈ A i)).mp hbad with ⟨i, hi⟩
  exact ⟨i, hu, hi⟩
  intro h
  rcases h with ⟨hu, i, _, hi⟩
  refine ⟨hu, ?_⟩
  intro hall
  exact hi (hall.2 i)
```

第二式も空の添字型を除外する必要はありません。

### 25. 演習8.3(1)：閉区間の和集合は実数全体

A_n = [-n,n] の和集合は実数全体です。任意の実数 x を取り、Archimedes性で |x| より大きい正の添字を選びます。

```lean
example : (⋃ n, TextII.closedFamily n) = (Set.univ : Set ℝ) := by
  ext x
  rw [Set.mem_iUnion]
  change (∃ n, x ∈ TextII.closedFamily n) ↔ True
  constructor
  intro h
  exact True.intro
  intro h
  rcases TextII.existsPositiveIndexGt |x| with ⟨n, hn⟩
  refine ⟨n, ?_⟩
  change -(n.val : ℝ) ≤ x ∧ x ≤ (n.val : ℝ)
  have hb := abs_lt.mp hn
  constructor
  exact le_of_lt hb.1
  exact le_of_lt hb.2
```

Archimedes性で選んだ添字は、x が和集合に属することの証人です。

### 26. 演習8.3(2)：半無限区間の共通部分は空

B_n = [n,∞) の共通部分は空です。すべての n に対して n ≤ x が成り立つと仮定し、x より大きな添字を選んで矛盾を導きます。

```lean
example : (⋂ n, TextII.rayFamily n) = (∅ : Set ℝ) := by
  ext x
  rw [Set.mem_iInter]
  change (∀ n, x ∈ TextII.rayFamily n) ↔ False
  constructor
  intro hall
  rcases TextII.existsPositiveIndexGt x with ⟨n, hn⟩
  have hx := hall n
  change (n.val : ℝ) ≤ x at hx
  linarith
  intro hf
  exact False.elim hf
```

Archimedes性で選んだ添字は、全称命題に対する反例です。前問の存在の証人との違いを確認しましょう。

### 27. 補充演習：共通部分の定理とDe Morganを再利用する

例8.1前半と定理8.2の第二式を組み合わせます。左辺を共通部分の補集合に書き換え、その共通部分が {0} であることを使います。

```lean
example : (⋃ n, (TextII.centeredOpen n)ᶜ) = ({0} : Set ℝ)ᶜ := by
  rw [← TextII.complIInter TextII.centeredOpen]
  rw [TextII.centeredOpenInter]
```

証明済みの定理を組み合わせると、和集合は0以外の実数全体と分かります。

## 講座との対応と補足

講座の `push_cast` は第15問で `rw [Nat.cast_succ]`、`exact_mod_cast` は第16問で `exact Nat.cast_pos.mpr n.property` に置き換えています。どちらも具体的な型変換の定理を使う方法です。`radius` は実数の除法を使うため noncomputable def としています。

集合族 A i ⊆ U の場合、相対和集合は型全体での和集合と一致します。相対共通部分については空の添字型でも U を保持する必要があります。任意の集合 I を添字集合とするには部分型 `{i : ι // i ∈ I}` を使えます。

第20問の各区間が空でないことは、半径の半分がその区間に属することから分かります。共通部分は極限と同じ概念ではありません。

## 確認問題

1. ι は何を表すか。
2. 和集合に対応する量化記号は何か。
3. 共通部分の所属条件を変換する定理は何か。
4. 空の添字集合に関する共通部分は何か。
5. (-1/n,1/n) の全共通部分は何か。
6. (0,1/n) の全共通部分は何か。
7. 共通部分の補集合は何か。
8. Archimedes 性で何を選べるか。

解答：1. 添字の型。2. ∃。3. Set.mem_iInter。4. 全体集合 U。5. {0}。6. ∅。7. 各補集合の和集合。8. 与えられた実数より大きい自然数。

## 次回

冪集合と直積。
