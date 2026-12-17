# 第11回　同値関係と商集合

[学習ルート](curriculum.md)　｜　[教材トップ](../README.md)

全33問。同値類の一致を証明し、分割と商集合の関係を説明することが目標です。各問の解答は必要なときだけ開いてください。

[通常の Lean で試す補充教材](../Test/World11Supplement.lean)

## 第1問　三つの性質から同値関係へ

整数を偶奇で分けます。たとえば 1 と 5 は違う整数ですが、差は偶数です。二項関係を同値関係として扱うには、どの三つの性質をそろえればよいでしょうか。

```lean
example : Equivalence TextII.evenDiff := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 紙の証明
差が 0 なら偶数です。差が 2k なら逆向きの差は −2k で、二つの差が 2k と 2l なら両端の差は 2(k+l) です。よって反射性・対称性・推移性がすべて成り立ちます。

### Lean での証明

```lean
example : Equivalence TextII.evenDiff := by
  constructor
  exact TextII.evenDiffRefl
  exact fun {a b} hab => TextII.evenDiffSymm a b hab
  exact fun {a b c} hab hbc => TextII.evenDiffTrans a b c hab hbc
```

</details>

## 第2問　3を法とする合同：成立

`modRel d m n` は m−n が d の整数倍であるという関係です。1 と 4 の順番に注意して、差を 3 倍で表す整数を探しましょう。

```lean
example : TextII.modRel 3 1 4 := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 紙の証明
1−4 は −3 で、3×(−1) と書けます。したがって 1 と 4 は 3 を法として合同です。倍数を表す整数には負の数も使えます。

### Lean での証明

```lean
example : TextII.modRel 3 1 4 := by
  unfold TextII.modRel
  refine ⟨-1, ?_⟩
  norm_num
```

</details>

## 第3問　3を法とする合同：不成立

今度は 1 と 2 を比べます。合同であるという仮定から「ある整数が存在する」と言えたら、その整数が満たす等式を調べましょう。

```lean
example : ¬ TextII.modRel 3 1 2 := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 紙の証明
合同なら整数 k があって −1 = 3k です。ところが 3k は 3 で割り切れ、−1 は割り切れません。この矛盾により 1 と 2 は 3 を法として合同ではありません。

### Lean での証明

```lean
example : ¬ TextII.modRel 3 1 2 := by
  intro h
  rcases h with ⟨k, hk⟩
  omega
```

</details>

## 第4問　任意の法についての反射性

法 d を任意の整数に広げます。どの m についても m と自分自身との差は同じです。その差を d 倍で表してください。

```lean
example (d : ℤ) : TextII.RelRefl (TextII.modRel d) := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 紙の証明
任意の m に対して m−m = 0 = d×0 です。証人を 0 に選べるので反射性が成り立ちます。割り算をしていないため d = 0 でも成立します。

### Lean での証明

```lean
example (d : ℤ) : TextII.RelRefl (TextII.modRel d) := by
  intro m
  unfold TextII.modRel
  refine ⟨0, ?_⟩
  ring
```

</details>

## 第5問　任意の法についての対称性

m と n の順を交換したとき、差はどのように変化するでしょうか。元の合同を示す整数 k を取り出して、新しい証人を作ります。

```lean
example (d : ℤ) : TextII.RelSymm (TextII.modRel d) := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 紙の証明
m−n = dk とします。両辺の符号を反転すれば n−m = d(−k) です。−k も整数なので、n と m は同じ法で合同です。これが対称性です。

### Lean での証明

```lean
example (d : ℤ) : TextII.RelSymm (TextII.modRel d) := by
  intro m n hmn
  rcases hmn with ⟨k, hk⟩
  unfold TextII.modRel
  refine ⟨-k, ?_⟩
  nlinarith only [hk]
```

</details>

## 第6問　任意の法についての推移性

m と n、n と p の二つの合同から m と p の合同を示します。二つの差を並べ、途中の n を消す演算を考えましょう。

```lean
example (d : ℤ) : TextII.RelTrans (TextII.modRel d) := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 紙の証明
m−n = dk、n−p = dl となる整数 k, l を取ります。辺々を足せば m−p = d(k+l) です。整数 k+l が証人となるので推移性が従います。

### Lean での証明

```lean
example (d : ℤ) : TextII.RelTrans (TextII.modRel d) := by
  intro m n p hmn hnp
  rcases hmn with ⟨k, hk⟩
  rcases hnp with ⟨l, hl⟩
  unfold TextII.modRel
  refine ⟨k + l, ?_⟩
  nlinarith only [hk, hl]
```

</details>

## 第7問　合同関係は同値関係

固定した d に対し、合同を同値関係としてまとめます。`Equivalence` は反射性・対称性・推移性をこの順で受け取ります。

```lean
example (d : ℤ) : Equivalence (TextII.modRel d) := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 紙の証明
自分自身との差には 0、向きを変えた差には −k、二つをつないだ差には k+l が使えます。この三つの事実がそろったので、固定した d に対する合同は同値関係です。

### Lean での証明

```lean
example (d : ℤ) : Equivalence (TextII.modRel d) := by
  constructor
  exact TextII.modRelRefl d
  exact fun {m n} hmn => TextII.modRelSymm d m n hmn
  exact fun {m n p} hmn hnp => TextII.modRelTrans d m n p hmn hnp
```

</details>

## 第8問　同値類への所属の定義

代表元 a を固定します。`eqClass R a` は a と関係 R で結ばれる x の集合です。集合に属するという言葉を関係の言葉に直しましょう。

```lean
example {α : Type*} (R : α → α → Prop) (a x : α) : x ∈ TextII.eqClass R a ↔ R x a := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 紙の証明
定義によって x が a の類に属することと R x a は同じ条件です。この読み替え自体には反射性さえ要りません。次問から使う `TextII.mem_eqClass` がこの読み替えです。

### Lean での証明

```lean
example {α : Type*} (R : α → α → Prop) (a x : α) : x ∈ TextII.eqClass R a ↔ R x a := by
  rfl
```

</details>

## 第9問　代表元自身は同値類に属する

a は自分の同値類に入るでしょうか。所属条件を関係に戻すと、同値関係の三条件のうち必要な一つが分かります。

```lean
example {α : Type*} {R : α → α → Prop} (h : Equivalence R) (a : α) : a ∈ TextII.eqClass R a := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 紙の証明
a が自分の類に属するための条件は `R a a` です。これは R の反射性から従います。したがってどの同値類も、少なくとも代表元を含みます。

### Lean での証明

```lean
example {α : Type*} {R : α → α → Prop} (h : Equivalence R) (a : α) : a ∈ TextII.eqClass R a := by
  simp only [TextII.mem_eqClass]
  exact h.refl a
```

</details>

## 第10問　共通の元を持つ同値類は一致

二つの類に共通の元 x があるとします。まず a と b を x 経由で結び、次に任意の y の所属を比べます。x と y の役割を分けてください。

```lean
example {α : Type*} {R : α → α → Prop} (h : Equivalence R) (a b : α) (hc : ∃ x : α, x ∈ TextII.eqClass R a ∧ x ∈ TextII.eqClass R b) : TextII.eqClass R a = TextII.eqClass R b := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 紙の証明
R x a と R x b から、対称性と推移性により `R a b` が従います。任意の y について R y a なら R y b です。逆も `R b a` を使えば同様です。よって二つの類は同じ元をもち、一致します。

### Lean での証明

```lean
example {α : Type*} {R : α → α → Prop} (h : Equivalence R) (a b : α) (hc : ∃ x : α, x ∈ TextII.eqClass R a ∧ x ∈ TextII.eqClass R b) : TextII.eqClass R a = TextII.eqClass R b := by
  rcases hc with ⟨x, hxa, hxb⟩
  simp only [TextII.mem_eqClass] at hxa
  simp only [TextII.mem_eqClass] at hxb
  have hax : R a x := h.symm hxa
  have hab : R a b := h.trans hax hxb
  apply Set.ext
  intro y
  simp only [TextII.mem_eqClass]
  constructor
  intro hya
  exact h.trans hya hab
  intro hyb
  exact h.trans hyb (h.symm hab)
```

</details>

## 第11問　同値性と同値類の等号

代表元 a, b が同値であることと、二つの同値類が集合として等しいことを結びます。順方向では共通の元を一つ、逆方向では移し替える所属を一つ探します。

```lean
example {α : Type*} {R : α → α → Prop} (h : Equivalence R) (a b : α) : R a b ↔ TextII.eqClass R a = TextII.eqClass R b := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 紙の証明
`R a b` なら反射性により a は両方の類に属し、共通の元をもつ二つの類は一致します。逆に二つの類が等しければ、自分の類に属する a は b の類にも属します。これは `R a b` です。

### Lean での証明

```lean
example {α : Type*} {R : α → α → Prop} (h : Equivalence R) (a b : α) : R a b ↔ TextII.eqClass R a = TextII.eqClass R b := by
  constructor
  intro hab
  apply TextII.classEqOfCommon h a b
  refine ⟨a, ?_, ?_⟩
  exact h.refl a
  exact hab
  intro heq
  have ha : a ∈ TextII.eqClass R a := h.refl a
  rw [heq] at ha
  exact ha
```

</details>

## 第12問　合同な整数の同値類は等しい

3 の倍数全体を、代表元 3 で書いても 0 で書いても同じ集合になることを示します。すべての元を調べずに済む条件を前問で得ました。

```lean
example : TextII.eqClass (TextII.modRel 3) 3 = TextII.eqClass (TextII.modRel 3) 0 := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 紙の証明
3−0 = 3×1 より、3 と 0 は 3 を法として合同です。同値な二つの代表元は同じ同値類を定めるので、代表元を 3 から 0 に替えても集合は変わりません。

### Lean での証明

```lean
example : TextII.eqClass (TextII.modRel 3) 3 = TextII.eqClass (TextII.modRel 3) 0 := by
  apply (TextII.classEqIff (TextII.modRelEquiv 3) 3 0).mp
  refine ⟨1, ?_⟩
  norm_num
```

</details>

## 第13問　分割の準備：各同値類は空でない

`classes R` の元 S は一つの同値類、つまり集合です。S が空でないことを示すために、どんな元を取り出せるでしょうか。

```lean
example {α : Type*} {R : α → α → Prop} (h : Equivalence R) (S : Set α) (hS : S ∈ TextII.classes R) : ∃ x, x ∈ S := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 紙の証明
S が同値類全体に属するという定義から、S を a の類と書けます。反射性から a はその類に属します。したがって S の元が少なくとも一つ存在します。

### Lean での証明

```lean
example {α : Type*} {R : α → α → Prop} (h : Equivalence R) (S : Set α) (hS : S ∈ TextII.classes R) : ∃ x, x ∈ S := by
  rcases hS with ⟨a, heq⟩
  subst S
  exact ⟨a, h.refl a⟩
```

</details>

## 第14問　分割の準備：交わるブロックは一致する

分割の二番目の条件です。二つのブロック S, T に共通の元 x が与えられています。それぞれを代表元で表してから、既に示した結果を使います。

```lean
example {α : Type*} {R : α → α → Prop} (h : Equivalence R) (S T : Set α) (hS : S ∈ TextII.classes R) (hT : T ∈ TextII.classes R) (x : α) (hxS : x ∈ S) (hxT : x ∈ T) : S = T := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 紙の証明
S, T をそれぞれ a, b の同値類と書きます。仮定から x が両方の類に属するので、共通の元をもつ同値類の一致を適用すれば S = T を得ます。

### Lean での証明

```lean
example {α : Type*} {R : α → α → Prop} (h : Equivalence R) (S T : Set α) (hS : S ∈ TextII.classes R) (hT : T ∈ TextII.classes R) (x : α) (hxS : x ∈ S) (hxT : x ∈ T) : S = T := by
  rcases hS with ⟨a, ha⟩
  subst S
  rcases hT with ⟨b, hb⟩
  subst T
  exact TextII.classEqOfCommon h a b ⟨x, hxS, hxT⟩
```

</details>

## 第15問　分割の準備：同値類で全体を覆う

任意の x がどれかのブロックに入ることを示します。候補の集合を選ぶと、同値類の一つであることと x を含むことの二つが残ります。

```lean
example {α : Type*} {R : α → α → Prop} (h : Equivalence R) (x : α) : ∃ S ∈ TextII.classes R, x ∈ S := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 紙の証明
x 自身を代表元とする同値類を選びます。これは定義から同値類全体に属し、反射性から x を含みます。どの x でも同じ選び方ができるので全体を覆います。

### Lean での証明

```lean
example {α : Type*} {R : α → α → Prop} (h : Equivalence R) (x : α) : ∃ S ∈ TextII.classes R, x ∈ S := by
  refine ⟨TextII.eqClass R x, ?_, ?_⟩
  exact ⟨x, rfl⟩
  exact h.refl x
```

</details>

## 第16問　同値関係から分割を作る

分割の条件をまとめます。各ブロックが空でないこと、交わるブロックは一致すること、全体を覆うことの三つを前の三問と対応させましょう。

```lean
example {α : Type*} {R : α → α → Prop} (h : Equivalence R) : TextII.IsPartition (TextII.classes R) := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 紙の証明
各同値類は代表元を含みます。二つの類が交われば対称性と推移性で一致します。また任意の元は自分の類に属します。したがって同値類全体は分割の三条件を満たします。

### Lean での証明

```lean
example {α : Type*} {R : α → α → Prop} (h : Equivalence R) : TextII.IsPartition (TextII.classes R) := by
  unfold TextII.IsPartition
  constructor
  intro S hS
  exact TextII.classNonempty h S hS
  constructor
  intro S hS T hT x hxS hxT
  exact TextII.classOverlap h S T hS hT x hxS hxT
  intro x
  exact TextII.classCover h x
```

</details>

## 第17問　分割から作る関係：反射性

今度は分割 P から関係を作ります。`sameBlock P a b` は両方を含むブロックが少なくとも一つあるという意味です。a と a の場合を考えます。

```lean
example {α : Type*} {P : Set (Set α)} (hP : TextII.IsPartition P) : TextII.RelRefl (TextII.sameBlock P) := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 紙の証明
分割が全体を覆うので a を含むブロック S を取れます。a が S に属するという同じ事実を二回使えば、a と自分自身が同じブロックに入ることが分かります。

### Lean での証明

```lean
example {α : Type*} {P : Set (Set α)} (hP : TextII.IsPartition P) : TextII.RelRefl (TextII.sameBlock P) := by
  intro a
  rcases hP.2.2 a with ⟨S, hS, ha⟩
  exact ⟨S, hS, ha, ha⟩
```

</details>

## 第18問　分割から作る関係：対称性

共通のブロックを一つ取ってみましょう。a と b を入れ替えるとき、ブロック自体を選び直す必要があるか考えます。

```lean
example {α : Type*} (P : Set (Set α)) : TextII.RelSymm (TextII.sameBlock P) := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 紙の証明
a と b が同じブロック S に入るなら、b と a も S に入ります。二つの所属を提示する順を入れ替えるだけです。この議論は任意の集合族で成り立ちます。

### Lean での証明

```lean
example {α : Type*} (P : Set (Set α)) : TextII.RelSymm (TextII.sameBlock P) := by
  intro a b hab
  rcases hab with ⟨S, hS, ha, hb⟩
  exact ⟨S, hS, hb, ha⟩
```

</details>

## 第19問　分割から作る関係：推移性

a と b を含む S、b と c を含む T は、最初から同じ名前ではありません。分割であることをどこで使うかが鍵です。

```lean
example {α : Type*} {P : Set (Set α)} (hP : TextII.IsPartition P) : TextII.RelTrans (TextII.sameBlock P) := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 紙の証明
b は S と T の共通の元なので、分割の条件から S = T です。したがって c も S に属します。a と c の共通のブロックとして S を選ぶことができ、推移性が従います。

### Lean での証明

```lean
example {α : Type*} {P : Set (Set α)} (hP : TextII.IsPartition P) : TextII.RelTrans (TextII.sameBlock P) := by
  intro a b c hab hbc
  rcases hab with ⟨S, hS, ha, hb⟩
  rcases hbc with ⟨T, hT, hbT, hc⟩
  have hST : S = T := hP.2.1 S hS T hT b hb hbT
  rw [← hST] at hc
  exact ⟨S, hS, ha, hc⟩
```

</details>

## 第20問　分割から同値関係を作る

同じブロックに属するという関係について、反射性、対称性、推移性をまとめます。どの性質が分割のどの条件を使ったかを振り返りましょう。

```lean
example {α : Type*} {P : Set (Set α)} (hP : TextII.IsPartition P) : Equivalence (TextII.sameBlock P) := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 紙の証明
全体を覆うので反射性が成り立ち、二つの所属の交換で対称性が成り立ちます。さらに中間の元を共有する二ブロックは一致するので推移性も成り立ち、同値関係を得ます。

### Lean での証明

```lean
example {α : Type*} {P : Set (Set α)} (hP : TextII.IsPartition P) : Equivalence (TextII.sameBlock P) := by
  constructor
  exact TextII.sameBlockRefl hP
  exact fun {a b} hab => TextII.sameBlockSymm P a b hab
  exact fun {a b c} hab hbc => TextII.sameBlockTrans hP a b c hab hbc
```

</details>

## 第21問　同値関係を一往復して復元する

関係 R から同値類全体を作り、そこから関係を作り直します。同じ類に入ることと `R a b` が同値だと示せば、情報を失っていないと言えます。

```lean
example {α : Type*} {R : α → α → Prop} (h : Equivalence R) (a b : α) : TextII.sameBlock (TextII.classes R) a b ↔ R a b := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 紙の証明
共通の類の代表元を c とすれば `R a c` と `R b c` です。後者を反転してつなぐと `R a b` です。逆に `R a b` なら a と b はともに b の類に入ります。よって元の関係を復元できます。

### Lean での証明

```lean
example {α : Type*} {R : α → α → Prop} (h : Equivalence R) (a b : α) : TextII.sameBlock (TextII.classes R) a b ↔ R a b := by
  constructor
  intro hab
  rcases hab with ⟨S, hS, ha, hb⟩
  rcases hS with ⟨c, heq⟩
  subst S
  simp only [TextII.mem_eqClass] at ha
  simp only [TextII.mem_eqClass] at hb
  exact h.trans ha (h.symm hb)
  intro hab
  exact ⟨TextII.eqClass R b, ⟨b, rfl⟩, hab, h.refl b⟩
```

</details>

## 第22問　分割の復元の準備：ブロックと同値類の一致

分割の一つのブロック S とその元 a を固定します。新しい関係での a の同値類に入る x と、S の元 x を比べてください。

```lean
example {α : Type*} {P : Set (Set α)} (hP : TextII.IsPartition P) (S : Set α) (hS : S ∈ P) (a : α) (ha : a ∈ S) : TextII.eqClass (TextII.sameBlock P) a = S := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 紙の証明
a と x を含むブロック T があれば、T と S は a を共有するので一致し、x は S に属します。逆に x が S に属すれば S 自身が a と x の共通ブロックです。よって二つの集合は一致します。

### Lean での証明

```lean
example {α : Type*} {P : Set (Set α)} (hP : TextII.IsPartition P) (S : Set α) (hS : S ∈ P) (a : α) (ha : a ∈ S) : TextII.eqClass (TextII.sameBlock P) a = S := by
  apply Set.ext
  intro x
  simp only [TextII.mem_eqClass]
  constructor
  intro hx
  rcases hx with ⟨T, hT, hxT, haT⟩
  have hTS : T = S := hP.2.1 T hT S hS a haT ha
  rw [← hTS]
  exact hxT
  intro hx
  exact ⟨S, hS, hx, ha⟩
```

</details>

## 第23問　分割を一往復して復元する

分割 P に戻れるかを、集合族の等号として示します。外延性の後に取る S は元の型の要素ではなく、その型の部分集合です。

```lean
example {α : Type*} {P : Set (Set α)} (hP : TextII.IsPartition P) : TextII.classes (TextII.sameBlock P) = P := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 紙の証明
新しい同値類の代表元 a は P のあるブロックに入り、前問からその類はこのブロックに一致します。逆に P の各ブロックは空でないので代表元を選べます。その元の類が元のブロックです。よって集合族は一致します。

### Lean での証明

```lean
example {α : Type*} {P : Set (Set α)} (hP : TextII.IsPartition P) : TextII.classes (TextII.sameBlock P) = P := by
  apply Set.ext
  intro S
  constructor
  intro hS
  rcases hS with ⟨a, heq⟩
  subst S
  rcases hP.2.2 a with ⟨T, hT, ha⟩
  rw [TextII.blockClassEq hP T hT a ha]
  exact hT
  intro hS
  rcases hP.1 S hS with ⟨a, ha⟩
  refine ⟨a, ?_⟩
  rw [TextII.blockClassEq hP S hS a ha]
```

</details>

## 第24問　商型：同値な代表元は等しい

`q3` は整数を法 3 の商型に送る写像です。`Quotient.sound` を使うと、商型の等号を代表元の合同に帰着できます。

```lean
example : TextII.q3 1 = TextII.q3 4 := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 紙の証明
1−4 = 3×(−1) なので 1 と 4 は法 3 で合同です。よって商型の元としては一致します。代表元として選んだ整数そのものは異なっています。

### Lean での証明

```lean
example : TextII.q3 1 = TextII.q3 4 := by
  unfold TextII.q3
  apply Quotient.sound
  change TextII.modRel 3 1 4
  refine ⟨-1, ?_⟩
  norm_num
```

</details>

## 第25問　商型：同値でない代表元は異なる

逆に `Quotient.exact` は商型の等号から代表元の関係を取り出します。1 と 2 が同じ類を表すと仮定して矛盾を探します。

```lean
example : TextII.q3 1 ≠ TextII.q3 2 := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 紙の証明
もし二つの商型の元が等しければ 1 と 2 は法 3 で合同です。すなわち −1 が 3 の整数倍になり、矛盾します。したがって二つの商型の元は異なります。

### Lean での証明

```lean
example : TextII.q3 1 ≠ TextII.q3 2 := by
  intro h
  unfold TextII.q3 at h
  have hr : TextII.modRel 3 1 2 := Quotient.exact h
  rcases hr with ⟨k, hk⟩
  omega
```

</details>

## 第26問　法4の同値類の具体的な形

法 4 で r を代表元とする類を、整数 k を使って記述します。差の形と和の形を行き来するとき、証人 k はそのまま使えます。

```lean
example (r : ℤ) : TextII.class4 r = {x : ℤ | ∃ k : ℤ, x = 4 * k + r} := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 紙の証明
任意の x について、x が r の類に入るとは x−r = 4k となる整数 k があることです。両辺に r を加えれば x = 4k+r です。逆は r を引けばよいので二つの集合は一致します。

### Lean での証明

```lean
example (r : ℤ) : TextII.class4 r = {x : ℤ | ∃ k : ℤ, x = 4 * k + r} := by
  apply Set.ext
  intro x
  simp only [TextII.class4, TextII.mem_eqClass, TextII.modRel, Set.mem_ofPred_eq]
  constructor
  intro h
  rcases h with ⟨k, hk⟩
  refine ⟨k, ?_⟩
  omega
  intro h
  rcases h with ⟨k, hk⟩
  refine ⟨k, ?_⟩
  omega
```

</details>

## 第27問　整数は剰余と合同

整数 n に対する余り `n % 4` を代表元にできる理由を示します。差が 4 の何倍になるか、商と余りの等式から読み取ってください。

```lean
example (n : ℤ) : TextII.modRel 4 n (n % 4) := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 紙の証明
整数の除法により n = 4×(n / 4) + n % 4 です。余りを左に移すと、n と余りの差は商の 4 倍です。よって二つの整数は法 4 で合同です。

### Lean での証明

```lean
example (n : ℤ) : TextII.modRel 4 n (n % 4) := by
  refine ⟨n / 4, ?_⟩
  omega
```

</details>

## 第28問　剰余は四通り

負の整数も含めて考えます。正の 4 で割った余りにはどのような範囲の制約があるでしょうか。

```lean
example (n : ℤ) : n % 4 = 0 ∨ n % 4 = 1 ∨ n % 4 = 2 ∨ n % 4 = 3 := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 紙の証明
除法の余り r は 0 ≤ r < 4 を満たします。この範囲の整数は 0, 1, 2, 3 の四つだけです。たとえば −1 も 4×(−1)+3 なので余りは 3 です。

### Lean での証明

```lean
example (n : ℤ) : n % 4 = 0 ∨ n % 4 = 1 ∨ n % 4 = 2 ∨ n % 4 = 3 := by
  omega
```

</details>

## 第29問　同値類は四つの候補に限られる

候補が四つで足りることを示します。まず余りに代表元を替え、次に余りの四通りを調べます。

```lean
example (n : ℤ) : TextII.class4 n = TextII.class4 0 ∨ TextII.class4 n = TextII.class4 1 ∨ TextII.class4 n = TextII.class4 2 ∨ TextII.class4 n = TextII.class4 3 := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 紙の証明
n は余りと合同なので、同値類の代表元を n から n % 4 に替えられます。余りは 0, 1, 2, 3 のいずれかです。したがって任意の同値類が四つの候補に含まれます。

### Lean での証明

```lean
example (n : ℤ) : TextII.class4 n = TextII.class4 0 ∨ TextII.class4 n = TextII.class4 1 ∨ TextII.class4 n = TextII.class4 2 ∨ TextII.class4 n = TextII.class4 3 := by
  have hmod := TextII.mod4Remainder n
  have heq := (TextII.classEqIff (TextII.modRelEquiv 4) _ _).mp hmod
  have hr := TextII.mod4RemainderCases n
  rcases hr with h0 | h1 | h2 | h3
  left
  rw [h0] at heq
  exact heq
  right
  left
  rw [h1] at heq
  exact heq
  right
  right
  left
  rw [h2] at heq
  exact heq
  right
  right
  right
  rw [h3] at heq
  exact heq
```

</details>

## 第30問　四つの同値類は互いに異なる

候補に重複がないことを確認します。範囲を限定しないと、たとえば 0 と 4 は違う整数でも同じ類になります。

```lean
example (r s : ℤ) (hr0 : 0 ≤ r) (hr4 : r < 4) (hs0 : 0 ≤ s) (hs4 : s < 4) (hne : r ≠ s) : TextII.class4 r ≠ TextII.class4 s := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 紙の証明
0 以上 4 未満の二つの整数の差は −3 以上 3 以下です。もし類が等しければ差は 4 の倍数ですが、この範囲の 4 の倍数は 0 だけです。代表元が等しくなるので仮定に反します。

### Lean での証明

```lean
example (r s : ℤ) (hr0 : 0 ≤ r) (hr4 : r < 4) (hs0 : 0 ≤ s) (hs4 : s < 4) (hne : r ≠ s) : TextII.class4 r ≠ TextII.class4 s := by
  intro heq
  have hr : TextII.modRel 4 r s := (TextII.classEqIff (TextII.modRelEquiv 4) r s).mpr heq
  rcases hr with ⟨k, hk⟩
  omega
```

</details>

## 第31問　商集合を列挙する

同値類全体という集合と、四つの同値類を並べた集合を比べます。各候補を実際に生む代表元を示す向きも忘れないようにしましょう。

```lean
example : TextII.classes (TextII.modRel 4) = ({TextII.class4 0, TextII.class4 1, TextII.class4 2, TextII.class4 3} : Set (Set ℤ)) := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 紙の証明
任意の類は余りを代表元にして四候補のどれかに書けます。逆に各候補は 0, 1, 2, 3 のいずれかを代表元とするので、確かに同値類です。前問より重複もなく、ちょうど四つです。

### Lean での証明

```lean
example : TextII.classes (TextII.modRel 4) = ({TextII.class4 0, TextII.class4 1, TextII.class4 2, TextII.class4 3} : Set (Set ℤ)) := by
  apply Set.ext
  intro S
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  intro hS
  rcases hS with ⟨n, heq⟩
  subst S
  exact TextII.mod4Four n
  intro hS
  rcases hS with h0 | h1 | h2 | h3
  subst S
  exact ⟨0, rfl⟩
  subst S
  exact ⟨1, rfl⟩
  subst S
  exact ⟨2, rfl⟩
  subst S
  exact ⟨3, rfl⟩
```

</details>

## 第32問　二つのブロックへの所属条件

二つのブロックは {1,3} と {2,4} です。これらは自然数全体を覆いません。ここでは同じブロックに入る条件だけを調べます。

```lean
example (a b : ℕ) : TextII.sameBlock TextII.blocks a b ↔ (a ∈ TextII.oddBlock ∧ b ∈ TextII.oddBlock) ∨ (a ∈ TextII.evenBlock ∧ b ∈ TextII.evenBlock) := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 紙の証明
共通のブロック S を取ると、それは {1,3} または {2,4} なので、対応する二つの所属を得ます。逆にどちらか一方に両方の数が入れば、そのブロックを証人に選べます。

### Lean での証明

```lean
example (a b : ℕ) : TextII.sameBlock TextII.blocks a b ↔ (a ∈ TextII.oddBlock ∧ b ∈ TextII.oddBlock) ∨ (a ∈ TextII.evenBlock ∧ b ∈ TextII.evenBlock) := by
  constructor
  intro h
  rcases h with ⟨S, hS, ha, hb⟩
  rw [TextII.mem_blocks] at hS
  rcases hS with hS | hS
  subst S
  left
  exact ⟨ha, hb⟩
  subst S
  right
  exact ⟨ha, hb⟩
  intro h
  rcases h with ⟨ha, hb⟩ | ⟨ha, hb⟩
  refine ⟨TextII.oddBlock, ?_, ha, hb⟩
  rw [TextII.mem_blocks]
  left
  rfl
  refine ⟨TextII.evenBlock, ?_, ha, hb⟩
  rw [TextII.mem_blocks]
  right
  rfl
```

</details>

## 第33問　分割が定める関係を列挙する

各ブロック内で順序対を作ります。同じ数を二度使う場合も数えます。長い列挙を再入力せず、`Set.mem_ofPred_eq` で左辺の条件だけを開きます。

```lean
example : {p : ℕ × ℕ | TextII.sameBlock TextII.blocks p.1 p.2} = ({(1,1), (1,3), (3,1), (3,3), (2,2), (2,4), (4,2), (4,4)} : Set (ℕ × ℕ)) := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 紙の証明
{1,3} からは (1,1), (1,3), (3,1), (3,3) が得られ、{2,4} からも同様に四組が得られます。二つの成分が同じブロックに属する条件はこの八組で尽き、各組は実際に条件を満たします。

### Lean での証明

```lean
example : {p : ℕ × ℕ | TextII.sameBlock TextII.blocks p.1 p.2} = ({(1,1), (1,3), (3,1), (3,3), (2,2), (2,4), (4,2), (4,4)} : Set (ℕ × ℕ)) := by
  apply Set.ext
  intro p
  rcases p with ⟨a, b⟩
  rw [Set.mem_ofPred_eq]
  rw [TextII.blockRelIff]
  simp only [TextII.oddBlock, TextII.evenBlock]
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
  simp only [TextII.pairEqIff]
  omega
```

</details>
