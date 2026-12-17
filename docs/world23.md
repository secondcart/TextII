# 第23回　ZFCの公理を眺める

[学習ルート](curriculum.md)　｜　[教材トップ](../README.md)

全35問。集合論の公理を仮定として明示し、どの結論に必要かを調べることが目標です。各問の解答は必要なときだけ開いてください。

[通常の Lean で試す補充教材](../Test/World23Supplement.lean)

## 第1問　外延性公理を適用する

E は抽象的な所属関係です。`Extensional E` は外延性を表す命題で、定義しただけで成立するわけではありません。`hExt` を仮定として受け取ります。

```lean
example {U : Type*} (E : U → U → Prop) (hExt : TextII.Extensional E) (A B : U) (h : ∀ x : U, E x A ↔ E x B) : A = B := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 証明を振り返る
外延性公理を仮定すると、任意の対象について二集合への所属が同値であれば二集合は等しくなります。集合の等しさを所属だけで判定できます。

### Lean での証明

```lean
example {U : Type*} (E : U → U → Prop) (hExt : TextII.Extensional E) (A B : U) (h : ∀ x : U, E x A ↔ E x B) : A = B := by
  exact hExt A B h
```

</details>

## 第2問　通常のLeanの集合の外延性

通常の `Set α` の外延性は Lean 内で証明済みの定理です。抽象的な関係 E の外延性を仮定することとは区別します。

```lean
example {α : Type*} (A B : Set α) (h : ∀ x : α, x ∈ A ↔ x ∈ B) : A = B := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 証明を振り返る
Lean の集合でも、各 x で二つの所属条件が同値なら外延性によって集合が一致します。抽象的な所属関係で仮定した原理の具体例です。

### Lean での証明

```lean
example {α : Type*} (A B : Set α) (h : ∀ x : α, x ∈ A ↔ x ∈ B) : A = B := by
  apply Set.ext
  exact h
```

</details>

## 第3問　外延性から空集合の一意性

`EmptySpec E A` は A が元を持たないという定義です。今回は空集合の存在ではなく、二つ存在するなら等しいことを証明します。

```lean
example {U : Type*} (E : U → U → Prop) (hExt : TextII.Extensional E) (A B : U) (hA : TextII.EmptySpec E A) (hB : TextII.EmptySpec E B) : A = B := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 証明を振り返る
二つの空集合のどちらにも元はありません。任意の元について所属条件はともに偽なので同値となり、外延性から空集合は一意です。

### Lean での証明

```lean
example {U : Type*} (E : U → U → Prop) (hExt : TextII.Extensional E) (A B : U) (hA : TextII.EmptySpec E A) (hB : TextII.EmptySpec E B) : A = B := by
  apply hExt A B
  intro x
  constructor
  intro hx
  exact False.elim (hA x hx)
  intro hx
  exact False.elim (hB x hx)
```

</details>

## 第4問　対の公理：二つの元を集める

E x A を「x は A に属する」と読みます。外延性は同じ元を持つ二つの対象を同一視し、対の公理は指定した二つの対象から集合を作ることを認めます。

対の公理が作るのは順序対ではなく、a と b を元として持つ集合です。

```lean
example {U : Type*} (E : U → U → Prop) (hPair : TextII.PairAxiom E) (a b : U) : ∃ C : U, E a C ∧ E b C := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 証明を振り返る
対の公理は、指定した二対象のどちらかに等しいものだけを元とする集合の存在を保証します。二対象が同じ場合も使えます。

### Lean での証明

```lean
example {U : Type*} (E : U → U → Prop) (hPair : TextII.PairAxiom E) (a b : U) : ∃ C : U, E a C ∧ E b C := by
  rcases hPair a b with ⟨C, hC⟩
  refine ⟨C, ?_⟩
  constructor
  exact (hC a).mpr (Or.inl rfl)
  exact (hC b).mpr (Or.inr rfl)
```

</details>

## 第5問　対の公理から一元集合の存在

E x A を「x は A に属する」と読みます。外延性は同じ元を持つ二つの対象を同一視し、対の公理は指定した二つの対象から集合を作ることを認めます。

同じ対象 a を二回指定します。

```lean
example {U : Type*} (E : U → U → Prop) (hPair : TextII.PairAxiom E) (a : U) : ∃ C : U, ∀ x : U, E x C ↔ x = a := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 紙の証明
対の公理で二つの対象を両方とも a に取ります。得られた C について、x が C に属することは x = a または x = a と同値です。どちらを選んでも条件は x = a なので、C は求める一元集合です。

### Lean での証明

```lean
example {U : Type*} (E : U → U → Prop) (hPair : TextII.PairAxiom E) (a : U) : ∃ C : U, ∀ x : U, E x C ↔ x = a := by
  rcases hPair a a with ⟨C, hC⟩
  refine ⟨C, ?_⟩
  intro x
  constructor
  intro hx
  exact ((hC x).mp hx).elim id id
  intro hx
  exact (hC x).mpr (Or.inl hx)
```

</details>

## 第6問　二つの集合の和：所属の順方向

A と B をまず一つの対にまとめてから、その元の中身を集めます。和集合と冪集合では、元を一段下りるのか、部分集合を一つの元と見るのかが違います。

D は A または B です。

```lean
example {U : Type*} (E : U → U → Prop) (A B C S x : U) (hC : ∀ z : U, E z C ↔ z = A ∨ z = B) (hS : ∀ z : U, E z S ↔ ∃ D : U, E D C ∧ E z D) (hx : E x S) : E x A ∨ E x B := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 証明を振り返る
対の和集合に入る元には、それを含む集合が対の中にあります。その集合は指定した二集合のいずれかなので、片方への所属が従います。

### Lean での証明

```lean
example {U : Type*} (E : U → U → Prop) (A B C S x : U) (hC : ∀ z : U, E z C ↔ z = A ∨ z = B) (hS : ∀ z : U, E z S ↔ ∃ D : U, E D C ∧ E z D) (hx : E x S) : E x A ∨ E x B := by
  rcases (hS x).mp hx with ⟨D, hDC, hxD⟩
  rcases (hC D).mp hDC with hDA | hDB
  left
  rw [hDA] at hxD
  exact hxD
  right
  rw [hDB] at hxD
  exact hxD
```

</details>

## 第7問　二つの集合の和：所属の逆方向

A と B をまず一つの対にまとめてから、その元の中身を集めます。和集合と冪集合では、元を一段下りるのか、部分集合を一つの元と見るのかが違います。

和集合の所属を存在命題に帰着します。

```lean
example {U : Type*} (E : U → U → Prop) (A B C S x : U) (hC : ∀ z : U, E z C ↔ z = A ∨ z = B) (hS : ∀ z : U, E z S ↔ ∃ D : U, E D C ∧ E z D) (hx : E x A ∨ E x B) : E x S := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 証明を振り返る
どちらか一方の集合に属すれば、その集合を対の中の証人として選べます。これで対の和集合への所属が得られます。

### Lean での証明

```lean
example {U : Type*} (E : U → U → Prop) (A B C S x : U) (hC : ∀ z : U, E z C ↔ z = A ∨ z = B) (hS : ∀ z : U, E z S ↔ ∃ D : U, E D C ∧ E z D) (hx : E x A ∨ E x B) : E x S := by
  apply (hS x).mpr
  rcases hx with hxA | hxB
  refine ⟨A, ?_, hxA⟩
  exact (hC A).mpr (Or.inl rfl)
  refine ⟨B, ?_, hxB⟩
  exact (hC B).mpr (Or.inr rfl)
```

</details>

## 第8問　対と和集合の公理から二集合の和の存在

和集合公理は集合族に適用します。二集合の和を作るには、対の公理でまず集合族を作る必要があります。

```lean
example {U : Type*} (E : U → U → Prop) (hPair : TextII.PairAxiom E) (hUnion : TextII.UnionAxiom E) (A B : U) : ∃ S : U, ∀ x : U, E x S ↔ E x A ∨ E x B := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 証明を振り返る
対の公理で二集合を一つにまとめ、和集合の公理でその元を集めます。所属条件を両向きに確認すると、求める二集合の和になります。

### Lean での証明

```lean
example {U : Type*} (E : U → U → Prop) (hPair : TextII.PairAxiom E) (hUnion : TextII.UnionAxiom E) (A B : U) : ∃ S : U, ∀ x : U, E x S ↔ E x A ∨ E x B := by
  rcases hPair A B with ⟨C, hC⟩
  rcases hUnion C with ⟨S, hS⟩
  refine ⟨S, ?_⟩
  intro x
  constructor
  intro hx
  exact TextII.binaryUnionForward E A B C S x hC hS hx
  intro hx
  exact TextII.binaryUnionBackward E A B C S x hC hS hx
```

</details>

## 第9問　抽象的な部分集合の反射性

A と B をまず一つの対にまとめてから、その元の中身を集めます。和集合と冪集合では、元を一段下りるのか、部分集合を一つの元と見るのかが違います。

ここで示すのは `TextII.ObjectSubset E A A` です。

```lean
example {U : Type*} (E : U → U → Prop) (A : U) : TextII.ObjectSubset E A A := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 証明を振り返る
部分集合の定義で両側に同じ集合を置くと、任意の元について同じ所属命題からそれ自身を導くことになります。

### Lean での証明

```lean
example {U : Type*} (E : U → U → Prop) (A : U) : TextII.ObjectSubset E A A := by
  intro x hx
  exact hx
```

</details>

## 第10問　冪集合公理：集合自身は冪集合の元

A と B をまず一つの対にまとめてから、その元の中身を集めます。和集合と冪集合では、元を一段下りるのか、部分集合を一つの元と見るのかが違います。

冪集合公理から P と所属条件を得ます。

```lean
example {U : Type*} (E : U → U → Prop) (hPower : TextII.PowerAxiom E) (A : U) : ∃ P : U, (∀ B : U, E B P ↔ TextII.ObjectSubset E B A) ∧ E A P := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 証明を振り返る
集合 A は自身の部分集合です。冪集合公理で得た対象の所属条件を A 自身に適用すれば、A がその元だと分かります。

### Lean での証明

```lean
example {U : Type*} (E : U → U → Prop) (hPower : TextII.PowerAxiom E) (A : U) : ∃ P : U, (∀ B : U, E B P ↔ TextII.ObjectSubset E B A) ∧ E A P := by
  rcases hPower A with ⟨P, hP⟩
  refine ⟨P, hP, ?_⟩
  apply (hP A).mpr
  exact TextII.objectSubsetRefl E A
```

</details>

## 第11問　型付き集合における分出

通常の `Set α` は述語であるため、部分集合を直接作れます。抽象的な所属関係では分出に相当する存在仮定が必要です。

```lean
example {α : Type*} (A : Set α) (P : α → Prop) : ∃ B : Set α, ∀ x : α, x ∈ B ↔ x ∈ A ∧ P x := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 証明を振り返る
Lean の型付き集合では、もとの集合への所属と述語を連言にした条件で、分出に対応する部分集合を指定できます。

### Lean での証明

```lean
example {α : Type*} (A : Set α) (P : α → Prop) : ∃ B : Set α, ∀ x : α, x ∈ B ↔ x ∈ A ∧ P x := by
  refine ⟨TextII.restrictSet A P, ?_⟩
  intro x
  rfl
```

</details>

## 第12問　分出で作られた対象は出発点の部分集合

分出では出発点 A が不可欠です。`SeparationFor` は一つの述語に関する高階論理の教材用表現であり、一階の公理図式そのものではありません。

```lean
example {U : Type*} (E : U → U → Prop) (P : U → Prop) (A : U) (hSep : TextII.SeparationFor E P) : ∃ B : U, TextII.ObjectSubset E B A ∧ (∀ x : U, E x B ↔ E x A ∧ P x) := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 証明を振り返る
分出の条件には出発点の集合への所属が含まれます。したがってどの述語で分出しても、得られる対象は元の集合の部分集合です。

### Lean での証明

```lean
example {U : Type*} (E : U → U → Prop) (P : U → Prop) (A : U) (hSep : TextII.SeparationFor E P) : ∃ B : U, TextII.ObjectSubset E B A ∧ (∀ x : U, E x B ↔ E x A ∧ P x) := by
  rcases hSep A with ⟨B, hB⟩
  refine ⟨B, ?_, hB⟩
  intro x hx
  exact ((hB x).mp hx).1
```

</details>

## 第13問　分出と無制限な内包の違い

この問題は説明問題です。分出は既存の集合 A の中から条件を満たす元を取り出します。無制限な内包は A を指定しません。

```lean
example {U : Type*} (E : U → U → Prop) (hSep : TextII.SeparationFor E (fun x => ¬ E x x)) (A : U) : ∃ R : U, TextII.ObjectSubset E R A ∧ ¬ E R A := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 紙の証明
分出によって A の元のうち自分自身に属さないものを集めて R とする。出発点を A に限ったので R は A の部分集合である。もし R 自身も A の元なら自己所属がその否定と同値になり、矛盾する。

### Lean での証明

```lean
example {U : Type*} (E : U → U → Prop) (hSep : TextII.SeparationFor E (fun x => ¬ E x x)) (A : U) : ∃ R : U, TextII.ObjectSubset E R A ∧ ¬ E R A := by
  rcases hSep A with ⟨R, hR⟩
  refine ⟨R, ?_⟩
  exact TextII.boundedRussellBoth E A R hR
```

</details>

## 第14問　共通部分の存在

共通部分は A の中から B にも属する元を取り出した集合です。B は述語を指定するパラメータです。

```lean
example {U : Type*} (E : U → U → Prop) (A B : U) (hSep : TextII.SeparationFor E (fun x => E x B)) : ∃ C : U, ∀ x : U, E x C ↔ E x A ∧ E x B := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 紙の証明
A を分出の出発点とし、B に属するという条件で元を選ぶ。こうして得た C に x が属することは、x が A にも B にも属することと同値である。これが求める共通部分の条件である。

### Lean での証明

```lean
example {U : Type*} (E : U → U → Prop) (A B : U) (hSep : TextII.SeparationFor E (fun x => E x B)) : ∃ C : U, ∀ x : U, E x C ↔ E x A ∧ E x B := by
  exact hSep A
```

</details>

## 第15問　差集合の存在

分出では、出発点 A の元のうち条件を満たすものだけを残せます。どの集合を出発点にし、残したい元をどう選ぶか考えましょう。

最初に選ぶ対象と、その選び方が条件を満たすことの証明を分けて考えます。

```lean
example {U : Type*} (E : U → U → Prop) (A B : U) (hSep : TextII.SeparationFor E (fun x => ¬ E x B)) : ∃ C : U, ∀ x : U, E x C ↔ E x A ∧ ¬ E x B := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 紙の証明
A の中から B に属さない元を分出する。分出した集合に属するには、A の元であることと B の元でないことの両方が必要十分であり、これは差集合の所属条件に一致する。

### Lean での証明

```lean
example {U : Type*} (E : U → U → Prop) (A B : U) (hSep : TextII.SeparationFor E (fun x => ¬ E x B)) : ∃ C : U, ∀ x : U, E x C ↔ E x A ∧ ¬ E x B := by
  exact hSep A
```

</details>

## 第16問　分出から空集合の存在

分出では、出発点 A の元のうち条件を満たすものだけを残せます。どの集合を出発点にし、残したい元をどう選ぶか考えましょう。

x が自分と異なるという条件で分出します。

```lean
example {U : Type*} (E : U → U → Prop) (A : U) (hSep : TextII.SeparationFor E (fun x => x ≠ x)) : ∃ e : U, TextII.EmptySpec E e := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 証明を振り返る
出発点の集合から x ≠ x を満たす元だけを分出します。どの元も自分自身に等しいので、できた集合には元がありません。

### Lean での証明

```lean
example {U : Type*} (E : U → U → Prop) (A : U) (hSep : TextII.SeparationFor E (fun x => x ≠ x)) : ∃ e : U, TextII.EmptySpec E e := by
  rcases hSep A with ⟨e, he⟩
  refine ⟨e, ?_⟩
  intro x hx
  have hn : x ≠ x := ((he x).mp hx).2
  exact hn rfl
```

</details>

## 第17問　置換の準備：恒等対応の一意存在

入力ごとに値がただ一つ決まる関係を考えます。置換は、ある集合の元に対応する値全体が再び集合になるという原理です。

最初に選ぶ対象と、その選び方が条件を満たすことの証明を分けて考えます。

```lean
example {U : Type*} (x : U) : ∃! y : U, y = x := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 証明を振り返る
x に対し y = x という条件を課すと、x 自身が答えであり、ほかの候補も x に等しくなります。これで存在と一意性がそろいます。

### Lean での証明

```lean
example {U : Type*} (x : U) : ∃! y : U, y = x := by
  refine ⟨x, rfl, ?_⟩
  intro y hy
  exact hy
```

</details>

## 第18問　置換の準備：各入力で一意に定まる

入力ごとに値がただ一つ決まる関係を考えます。置換は、ある集合の元に対応する値全体が再び集合になるという原理です。

ここで示すのは `∀ (x : U), E x A → ∃! y, y = x` です。

```lean
example {U : Type*} (E : U → U → Prop) (A : U) : ∀ x : U, E x A → ∃! y : U, y = x := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 証明を振り返る
任意の入力に対して恒等対応の出力は一つに決まります。したがって A の各元に制限しても、置換に必要な条件を満たします。

### Lean での証明

```lean
example {U : Type*} (E : U → U → Prop) (A : U) : ∀ x : U, E x A → ∃! y : U, y = x := by
  intro x hx
  exact TextII.identityUnique x
```

</details>

## 第19問　置換公理図式：恒等対応の値全体

置換は入力ごとに一意な出力を集める原理です。異なる入力が同じ出力を取っても構いません。恒等対応は置換の仮定の使い方を学ぶための例です。

```lean
example {U : Type*} (E : U → U → Prop) (hRep : TextII.ReplacementFor E (fun x y => y = x)) (A : U) : ∃ B : U, ∀ y : U, E y B ↔ E y A := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 証明を振り返る
A の各元を自分自身に対応させると、出力全体の所属条件は A への所属と同値です。置換が保証する集合の中身を具体的に読めました。

### Lean での証明

```lean
example {U : Type*} (E : U → U → Prop) (hRep : TextII.ReplacementFor E (fun x y => y = x)) (A : U) : ∃ B : U, ∀ y : U, E y B ↔ E y A := by
  have h : ∀ x : U, E x A → ∃! y : U, y = x := TextII.identityUniqueOn E A
  rcases hRep A h with ⟨B, hB⟩
  refine ⟨B, ?_⟩
  intro y
  constructor
  intro hy
  rcases (hB y).mp hy with ⟨x, hx, hyx⟩
  rw [hyx]
  exact hx
  intro hy
  exact (hB y).mpr ⟨y, hy, rfl⟩
```

</details>

## 第20問　通常のLeanでの像の存在

終域の型 β が既にあるため、通常の Lean の像は直接作れます。これは ZFC の置換公理図式そのものを証明したものではありません。

```lean
example {α β : Type*} (A : Set α) (f : α → β) : ∃ B : Set β, ∀ y : β, y ∈ B ↔ ∃ x ∈ A, f x = y := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 証明を振り返る
型付き集合で像を作るには、もとの集合にその値の原像があることを所属条件にします。これが写像の出力全体を集める操作です。

### Lean での証明

```lean
example {α β : Type*} (A : Set α) (f : α → β) : ∃ B : Set β, ∀ y : β, y ∈ B ↔ ∃ x ∈ A, f x = y := by
  refine ⟨f '' A, ?_⟩
  intro y
  rfl
```

</details>

## 第21問　集合論的後者：元の集合自身が属する

空集合を含み、A を含めばその後者 A ∪ {A} も含む集合を考えます。無限公理が与える対象と、そこから分出する対象を区別します。

後者の所属条件の逆方向を使います。

```lean
example {U : Type*} (E : U → U → Prop) (x s : U) (hs : TextII.SuccessorSpec E x s) : E x s := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 証明を振り返る
集合 x の後者は x の元に加えて x 自身を元として持ちます。x が空でも、この新たな一元の所属は必ず成立します。

### Lean での証明

```lean
example {U : Type*} (E : U → U → Prop) (x s : U) (hs : TextII.SuccessorSpec E x s) : E x s := by
  apply (hs x).mpr
  right
  rfl
```

</details>

## 第22問　無限公理から空集合の存在

この定式化の無限公理は空集合の存在を内部に含みます。I が自然数全体そのものだとは主張していません。

```lean
example {U : Type*} (E : U → U → Prop) (hInf : TextII.InfinityAxiom E) : ∃ e : U, TextII.EmptySpec E e := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 証明を振り返る
ここでの無限公理は、帰納的な集合とその中の空集合の存在を一緒に保証します。そのうち空集合に関する部分を使いました。

### Lean での証明

```lean
example {U : Type*} (E : U → U → Prop) (hInf : TextII.InfinityAxiom E) : ∃ e : U, TextII.EmptySpec E e := by
  rcases hInf with ⟨I, e, he, heI, hStep⟩
  exact ⟨e, he⟩
```

</details>

## 第23問　無限公理：後者について閉じていること

空集合を含み、A を含めばその後者 A ∪ {A} も含む集合を考えます。無限公理が与える対象と、そこから分出する対象を区別します。

空集合 e に後者の存在条件を適用します。

```lean
example {U : Type*} (E : U → U → Prop) (hInf : TextII.InfinityAxiom E) : ∃ I e s : U, TextII.EmptySpec E e ∧ E e I ∧ E s I ∧ TextII.SuccessorSpec E e s := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 証明を振り返る
帰納的な集合には空集合があり、各元の後者も入ります。空集合にこの閉性を一度適用すれば、最初の後者まで取り出せます。

### Lean での証明

```lean
example {U : Type*} (E : U → U → Prop) (hInf : TextII.InfinityAxiom E) : ∃ I e s : U, TextII.EmptySpec E e ∧ E e I ∧ E s I ∧ TextII.SuccessorSpec E e s := by
  rcases hInf with ⟨I, e, he, heI, hStep⟩
  rcases hStep e heI with ⟨s, hsI, hs⟩
  exact ⟨I, e, s, he, heI, hsI, hs⟩
```

</details>

## 第24問　無限と分出から空集合を得る

この無限公理の表現では分出を使わなくても空集合の存在が得られます。ここでは別の構成経路を確認します。

```lean
example {U : Type*} (E : U → U → Prop) (hInf : TextII.InfinityAxiom E) (hSep : TextII.SeparationFor E (fun x => x ≠ x)) : ∃ e : U, TextII.EmptySpec E e := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 証明を振り返る
無限公理から分出の出発点になる集合を得ます。そこで決して真にならない条件を使えば、分出を通じても空集合を作れます。

### Lean での証明

```lean
example {U : Type*} (E : U → U → Prop) (hInf : TextII.InfinityAxiom E) (hSep : TextII.SeparationFor E (fun x => x ≠ x)) : ∃ e : U, TextII.EmptySpec E e := by
  rcases hInf with ⟨I, e, he, heI, hStep⟩
  exact TextII.emptyExistsFromSeparation E I hSep
```

</details>

## 第25問　補充演習：空集合の一意存在

空集合を含み、A を含めばその後者 A ∪ {A} も含む集合を考えます。無限公理が与える対象と、そこから分出する対象を区別します。

最初に選ぶ対象と、その選び方が条件を満たすことの証明を分けて考えます。

```lean
example {U : Type*} (E : U → U → Prop) (hExt : TextII.Extensional E) (hInf : TextII.InfinityAxiom E) (hSep : TextII.SeparationFor E (fun x => x ≠ x)) : ∃! e : U, TextII.EmptySpec E e := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 紙の証明
無限公理から集合を一つ取り、その中で x ≠ x を満たすものを分出する。該当する元はないので空集合が得られる。別の空集合があっても所属条件は同じだから、外延性によって一致する。

### Lean での証明

```lean
example {U : Type*} (E : U → U → Prop) (hExt : TextII.Extensional E) (hInf : TextII.InfinityAxiom E) (hSep : TextII.SeparationFor E (fun x => x ≠ x)) : ∃! e : U, TextII.EmptySpec E e := by
  rcases TextII.emptyViaInfinitySeparation E hInf hSep with ⟨e, he⟩
  refine ⟨e, he, ?_⟩
  intro b hb
  exact TextII.emptyUnique E hExt b e hb he
```

</details>

## 第26問　正則性公理：共通の元を持たない元

正則性は非空の A のすべての元についてではなく、A と共通の元を持たない元が少なくとも一つ存在するという条件です。

```lean
example {U : Type*} (E : U → U → Prop) (hFound : TextII.FoundationAxiom E) (A : U) (hA : ∃ x : U, E x A) : ∃ x : U, E x A ∧ ∀ y : U, E y x → ¬ E y A := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 証明を振り返る
正則性公理により、空でない A の中に A と元を共有しない x が取れます。x に属する対象を一つ取っても、それは A の外にあります。

### Lean での証明

```lean
example {U : Type*} (E : U → U → Prop) (hFound : TextII.FoundationAxiom E) (A : U) (hA : ∃ x : U, E x A) : ∃ x : U, E x A ∧ ∀ y : U, E y x → ¬ E y A := by
  exact hFound A hA
```

</details>

## 第27問　対と正則性から自己所属の不存在

Russell の逆理には正則性は不要でした。今回は一般の自己所属の不存在を対と正則性の仮定から証明します。

```lean
example {U : Type*} (E : U → U → Prop) (hPair : TextII.PairAxiom E) (hFound : TextII.FoundationAxiom E) (x : U) : ¬ E x x := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 証明を振り返る
一点集合 {x} に正則性を使います。x が自分に属すれば、x と {x} は共通の元 x を持ってしまい、正則性に反します。

### Lean での証明

```lean
example {U : Type*} (E : U → U → Prop) (hPair : TextII.PairAxiom E) (hFound : TextII.FoundationAxiom E) (x : U) : ¬ E x x := by
  intro hxx
  rcases TextII.singletonExists E hPair x with ⟨C, hC⟩
  have hxC : E x C := (hC x).mpr rfl
  rcases hFound C ⟨x, hxC⟩ with ⟨z, hzC, hz⟩
  have hzx : z = x := (hC z).mp hzC
  rw [hzx] at hz
  exact hz x hxx hxC
```

</details>

## 第28問　二つの集合の所属循環は存在しない

正則性を二元集合 C に適用して、どちらの元も C と交わってしまうことから矛盾を導きます。x と y が異なるという仮定は不要です。

```lean
example {U : Type*} (E : U → U → Prop) (hPair : TextII.PairAxiom E) (hFound : TextII.FoundationAxiom E) (x y : U) : ¬ (E x y ∧ E y x) := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 紙の証明
x と y が互いに相手に属すと仮定し、対の公理でこの二つからなる集合 C を作る。C のどちらの元も、相手を C と共有する。これは C と元を共有しない元を要求する正則性公理に反する。

### Lean での証明

```lean
example {U : Type*} (E : U → U → Prop) (hPair : TextII.PairAxiom E) (hFound : TextII.FoundationAxiom E) (x y : U) : ¬ (E x y ∧ E y x) := by
  intro h
  rcases h with ⟨hxy, hyx⟩
  rcases hPair x y with ⟨C, hC⟩
  have hxC : E x C := (hC x).mpr (Or.inl rfl)
  have hyC : E y C := (hC y).mpr (Or.inr rfl)
  rcases hFound C ⟨x, hxC⟩ with ⟨z, hzC, hz⟩
  rcases (hC z).mp hzC with hzx | hzy
  rw [hzx] at hz
  exact hz y hyx hyC
  rw [hzy] at hz
  exact hz x hxy hxC
```

</details>

## 第29問　二元循環を持つ対象の不存在

正則性公理によれば、空でない集合 C には、C と元を一つも共有しない元があります。所属をたどって元の場所に戻れるとしたら、この性質と両立するでしょうか。

否定の中身を仮定したとき、どの事実と両立しなくなるかを探してください。

```lean
example {U : Type*} (E : U → U → Prop) (hPair : TextII.PairAxiom E) (hFound : TextII.FoundationAxiom E) : ¬ ∃ x y : U, E x y ∧ E y x := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 証明を振り返る
x と y が互いに属し合うと、対 {x, y} のどちらを選んでもその中に対の元が見つかります。正則性が求める元を選べないので矛盾です。

### Lean での証明

```lean
example {U : Type*} (E : U → U → Prop) (hPair : TextII.PairAxiom E) (hFound : TextII.FoundationAxiom E) : ¬ ∃ x y : U, E x y ∧ E y x := by
  intro h
  rcases h with ⟨x, y, hxy⟩
  exact TextII.noTwoCycle E hPair hFound x y hxy
```

</details>

## 第30問　正則性：すべての元に内部の先行元があることは不可能

有限の循環を一つの集合にまとめられれば、どの元にもその集合内の先行元が存在します。この一般的な矛盾の形を証明します。

```lean
example {U : Type*} (E : U → U → Prop) (hFound : TextII.FoundationAxiom E) (A : U) (hA : ∃ x : U, E x A) (hPred : ∀ x : U, E x A → ∃ y : U, E y A ∧ E y x) : False := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 証明を振り返る
A のどの元にも A 内の先行元があるとすると、正則性で選んだ A と元を共有しない対象にも共通の元ができてしまいます。

### Lean での証明

```lean
example {U : Type*} (E : U → U → Prop) (hFound : TextII.FoundationAxiom E) (A : U) (hA : ∃ x : U, E x A) (hPred : ∀ x : U, E x A → ∃ y : U, E y A ∧ E y x) : False := by
  rcases hFound A hA with ⟨x, hxA, hx⟩
  rcases hPred x hxA with ⟨y, hyA, hyx⟩
  exact hx y hyx hyA
```

</details>

## 第31問　無限降下：列の値全体の内部に先行元が存在する

正則性公理によれば、空でない集合 C には、C と元を一つも共有しない元があります。所属をたどって元の場所に戻れるとしたら、この性質と両立するでしょうか。

x が列の第 n 項に等しいことを得ます。

```lean
example {U : Type*} (E : U → U → Prop) (s : ℕ → U) (hStep : ∀ n : ℕ, E (s (n + 1)) (s n)) (X : U) (hX : ∀ z : U, E z X ↔ ∃ n : ℕ, z = s n) : ∀ x : U, E x X → ∃ y : U, E y X ∧ E y x := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 証明を振り返る
列の値 x を第 n 項と書けば、次の項は x に属し、同時に列の値全体の中にもあります。したがってどの項にも内部の先行元があります。

### Lean での証明

```lean
example {U : Type*} (E : U → U → Prop) (s : ℕ → U) (hStep : ∀ n : ℕ, E (s (n + 1)) (s n)) (X : U) (hX : ∀ z : U, E z X ↔ ∃ n : ℕ, z = s n) : ∀ x : U, E x X → ∃ y : U, E y X ∧ E y x := by
  intro x hx
  rcases (hX x).mp hx with ⟨n, hn⟩
  refine ⟨s (n + 1), ?_, ?_⟩
  exact (hX (s (n + 1))).mpr ⟨n + 1, rfl⟩
  rw [hn]
  exact hStep n
```

</details>

## 第32問　発展：値全体の存在を仮定した無限降下の排除

抽象的な E では、関数 s を与えただけで値全体が対象 X になるとは限りません。ここでは `hRange` を別途仮定し、置換から導出したとは主張しません。

```lean
example {U : Type*} (E : U → U → Prop) (hFound : TextII.FoundationAxiom E) (s : ℕ → U) (hStep : ∀ n : ℕ, E (s (n + 1)) (s n)) (hRange : ∃ X : U, ∀ z : U, E z X ↔ ∃ n : ℕ, z = s n) : False := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 証明を振り返る
列の値全体を集合にできれば、それは初項を含む非空集合です。どの項にも内部の先行元があるという性質は正則性と両立しません。

### Lean での証明

```lean
example {U : Type*} (E : U → U → Prop) (hFound : TextII.FoundationAxiom E) (s : ℕ → U) (hStep : ∀ n : ℕ, E (s (n + 1)) (s n)) (hRange : ∃ X : U, ∀ z : U, E z X ↔ ∃ n : ℕ, z = s n) : False := by
  rcases hRange with ⟨X, hX⟩
  have hs0 : E (s 0) X := (hX (s 0)).mpr ⟨0, rfl⟩
  have hp : ∀ x : U, E x X → ∃ y : U, E y X ∧ E y x := TextII.descendingRangePred E s hStep X hX
  exact TextII.foundationNoInternalPred E hFound X ⟨s 0, hs0⟩ hp
```

</details>

## 第33問　選択の原理：非空型から定数関数を作る

`chooseOne h` は `Classical.choice h` を包んだ学習用の定義です。今回は β から選んだ元をすべての入力に返す定数関数を構成します。この単純な非空性の命題は存在の分解によっても証明できます。次問では添字ごとに異なる型から同時に選びます。

```lean
example {α β : Type*} (h : Nonempty β) : Nonempty (α → β) := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 証明を振り返る
終域に元が一つあれば、どの入力にもその同じ元を返す定数関数が作れます。入力ごとに別の選択をする必要はありません。

### Lean での証明

```lean
example {α β : Type*} (h : Nonempty β) : Nonempty (α → β) := by
  refine ⟨?_⟩
  intro a
  exact TextII.chooseOne h
```

</details>

## 第34問　選択の原理：非空型の族から同時に選ぶ

添字ごとに型 B i が変わることを許した関数を作ります。`chooseOne` は Lean 自身の `Classical.choice` を使用します。ZFC の選択公理を直接証明したわけではありません。

```lean
example {ι : Type*} (B : ι → Type*) (h : ∀ i, Nonempty (B i)) : Nonempty ((i : ι) → B i) := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 証明を振り返る
添字によって選ぶ値の型が異なっても、各型が非空なら一つずつ選んで依存関数にまとめられます。これが同時選択の形です。

### Lean での証明

```lean
example {ι : Type*} (B : ι → Type*) (h : ∀ i, Nonempty (B i)) : Nonempty ((i : ι) → B i) := by
  refine ⟨?_⟩
  intro i
  exact TextII.chooseOne (h i)
```

</details>

## 第35問　明示的な規則による選択

各添字に対して候補があることと、すべての添字に一斉に値を割り当てる一つの関数があることを、量化の順番で区別します。

最初に選ぶ対象と、その選び方が条件を満たすことの証明を分けて考えます。

```lean
example : ∃ c : ℕ → ℕ, ∀ n, c n = n ∨ c n = n + 1 := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 証明を振り返る
n と n + 1 のどちらかを選ぶには、すべての n で n 自身を返せば十分です。この場合は選択関数を式で直接指定できます。

### Lean での証明

```lean
example : ∃ c : ℕ → ℕ, ∀ n, c n = n ∨ c n = n + 1 := by
  refine ⟨fun n => n, ?_⟩
  intro n
  exact Or.inl rfl
```

</details>
