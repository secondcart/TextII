# 第23回　ZFCの公理を眺める

[学習ルート](curriculum.md)　｜　[教材トップ](../README.md)

全35問。[第22回](world22.md)で調べた Russell の条件を手がかりに、集合を作るときの仮定と、作った集合が一つに決まるための仮定を区別します。`E x A` は「`x` は `A` の元」を意味します。

第10・23・35問には紙で考える課題があります。ゲームの模範解答と紙の解答例は別々に開けます。[補助教材](../Test/World23Supplement.lean) には各課題と関連する Lean の例と、`#print axioms` による確認を収めました。

通常の Lean で解答を試すときは、ファイルの冒頭に次の二行を置きます。

```lean
import Game.Topics.ZFCAxioms
open Set
```

## 第1問　同じ元を持つ対象と外延性

どの対象について調べても、`A` に属することと `B` に属することが同値なら、`A = B` と言えるでしょうか。

第22回と同様に `E x A` を「`x` は `A` の元」と読みます。`TextII.Extensional E` はその問いに肯定で答えるための条件です。今回はこれを `hExt` として仮定します。

```lean
example {U : Type*} (E : U → U → Prop) (hExt : TextII.Extensional E) (A B : U) (h : ∀ x : U, E x A ↔ E x B) : A = B := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 証明を振り返る
`h` はすべての対象について所属が一致することを述べます。その一致から等号を得る一歩に、外延性の仮定 `hExt` を使いました。

### Lean での証明

```lean
example {U : Type*} (E : U → U → Prop) (hExt : TextII.Extensional E) (A B : U) (h : ∀ x : U, E x A ↔ E x B) : A = B := by
  exact hExt A B h
```

</details>

## 第2問　型付き集合の外延性

第1問の対象を `Set α` の集合に替えると、仮定 `hExt` に当たる役割をどの定理が果たすでしょうか。

```lean
example {α : Type*} (A B : Set α) (h : ∀ x : α, x ∈ A ↔ x ∈ B) : A = B := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 証明を振り返る
`Set.ext h` は、各元についての同値 `h` を集合の等号に変えます。型付きの集合ではこの定理がすでにあるので、関係についての新しい仮定は要りません。

### Lean での証明

```lean
example {α : Type*} (A B : Set α) (h : ∀ x : α, x ∈ A ↔ x ∈ B) : A = B := by
  exact Set.ext h
```

</details>

## 第3問　空の対象は二つあっても一致する

第1問の外延性だけで、空集合についてどこまで分かるでしょうか。`TextII.EmptySpec E A` は「どの対象も `A` に属さない」という条件です。

```lean
example {U : Type*} (E : U → U → Prop) (hExt : TextII.Extensional E) (A B : U) (hA : TextII.EmptySpec E A) (hB : TextII.EmptySpec E B) : A = B := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 証明を振り返る
どんな `x` でも、`x ∈ A` を仮定すれば `A` が空であることに反し、`x ∈ B` でも同様です。したがって二つの所属は同値で、外延性から `A = B` です。ここで分かったのは一意性です。空の対象の存在は第16問で扱います。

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

## 第4問　対の公理で二つの対象を集める

二つの対象 `a` と `b` をともに元に持つ集合は、何があれば作れるでしょうか。対の公理は、元がちょうどこの二つの候補に限られる集合の存在を保証します。

```lean
example {U : Type*} (E : U → U → Prop) (hPair : TextII.PairAxiom E) (a b : U) : ∃ C : U, E a C ∧ E b C := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 証明を振り返る
対の公理から得た `C` には、`a = a` によって `a` が、`b = b` によって `b` が入ります。`a ≠ b` は仮定していません。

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

## 第5問　対の公理から一点集合を作る

第4問では対の二つの候補が異なるとは限りませんでした。この自由を使って、ちょうど `a` だけを元に持つ対象を作れますか。

```lean
example {U : Type*} (E : U → U → Prop) (hPair : TextII.PairAxiom E) (a : U) : ∃ C : U, ∀ x : U, E x C ↔ x = a := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 紙の証明
対の公理で二つの候補をともに `a` とします。得た `C` に `x` が属すれば、`x = a` または `x = a` です。どちらの場合も `x = a` を得ます。逆に `x = a` なら左の候補に当たるので `x ∈ C` です。したがって `C` は求める一点集合です。

### Lean での証明

```lean
example {U : Type*} (E : U → U → Prop) (hPair : TextII.PairAxiom E) (a : U) : ∃ C : U, ∀ x : U, E x C ↔ x = a := by
  rcases hPair a a with ⟨C, hC⟩
  refine ⟨C, ?_⟩
  intro x
  constructor
  intro hx
  rcases (hC x).mp hx with h1 | h2
  exact h1
  exact h2
  intro hx
  exact (hC x).mpr (Or.inl hx)
```

</details>

## 第6問　対の和集合から所属先を読み取る

`C = {A, B}` の元の中身を集めた `S = ⋃ C` を考えます。`x ∈ S` なら、`x` はどこから来たのでしょうか。

`hC` と `hS` はそれぞれ対と和集合の所属条件です。まず、この二条件だけを使います。

```lean
example {U : Type*} (E : U → U → Prop) (A B C S x : U) (hC : ∀ z : U, E z C ↔ z = A ∨ z = B) (hS : ∀ z : U, E z S ↔ ∃ D : U, E D C ∧ E z D) (hx : E x S) : E x A ∨ E x B := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 証明を振り返る
`x ∈ S` なら、`C` のある元 `D` に `x` が属します。`D` は `A` か `B` なので、どちらの場合も `x ∈ A ∨ x ∈ B` が得られます。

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

## 第7問　二つの所属先から和集合へ戻る

第6問の矢印を逆にたどります。`x` が `A` か `B` に属するとき、`C` の中に `x` を含む集合があるとどう説明できますか。

```lean
example {U : Type*} (E : U → U → Prop) (A B C S x : U) (hC : ∀ z : U, E z C ↔ z = A ∨ z = B) (hS : ∀ z : U, E z S ↔ ∃ D : U, E D C ∧ E z D) (hx : E x A ∨ E x B) : E x S := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 証明を振り返る
`x ∈ A` の場合は `A` が、`x ∈ B` の場合は `B` が、求める `C` の元です。どちらも和集合の所属条件を満たすので `x ∈ S` です。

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

## 第8問　対と和集合の公理から二集合の和を作る

第6・7問の `C` と `S` を、どの公理から、どの順に手に入れればよいでしょうか。

```lean
example {U : Type*} (E : U → U → Prop) (hPair : TextII.PairAxiom E) (hUnion : TextII.UnionAxiom E) (A B : U) : ∃ S : U, ∀ x : U, E x S ↔ E x A ∨ E x B := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 証明を振り返る
まず対の公理で `{A, B}` を作り、次に和集合公理でその中身を集めます。得られた集合に属することと、`A` または `B` に属することの同値は、第6・7問で両方向とも証明済みです。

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

## 第9問　どの集合も自分の部分集合になる

冪集合の準備として、第22回で使った `TextII.ObjectSubset` に戻ります。`A ⊆ A` を言うために `A ∈ A` を調べる必要はあるでしょうか。

```lean
example {U : Type*} (E : U → U → Prop) (A : U) : TextII.ObjectSubset E A A := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 証明を振り返る
必要なのは各 `x` についての `E x A → E x A` だけです。自己所属の有無にかかわらず、包含の反射性は成り立ちます。

### Lean での証明

```lean
example {U : Type*} (E : U → U → Prop) (A : U) : TextII.ObjectSubset E A A := by
  intro x hx
  exact hx
```

</details>

## 第10問　冪集合は元の集合自身を含む

第9問の包含を冪集合への所属に読み替えると、`A` 自身はどこに入りますか。冪集合公理では、`P` の元の条件を `A` の部分集合であることと定めます。

```lean
example {U : Type*} (E : U → U → Prop) (hPower : TextII.PowerAxiom E) (A : U) : ∃ P : U, (∀ B : U, E B P ↔ TextII.ObjectSubset E B A) ∧ E A P := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 証明を振り返る
冪集合を `P` とすると、`A ∈ P` の条件は `A ⊆ A` です。第9問で確かめたので `A ∈ 𝒫(A)` が分かります。`A ∈ A` を示したわけではありません。

### Lean での証明

```lean
example {U : Type*} (E : U → U → Prop) (hPower : TextII.PowerAxiom E) (A : U) : ∃ P : U, (∀ B : U, E B P ↔ TextII.ObjectSubset E B A) ∧ E A P := by
  rcases hPower A with ⟨P, hP⟩
  refine ⟨P, hP, ?_⟩
  apply (hP A).mpr
  exact TextII.objectSubsetRefl E A
```

</details>

### 紙で考える課題

`A = {∅, {∅}}` とします。`𝒫(A)` の元をすべて書き、`A ∈ 𝒫(A)` を確かめてください。さらに `⋃ A` を求め、二つの操作でどこを一段下り、何を一つの元として扱ったか説明してください。

<details>
<summary>紙の課題の解答例を開く</summary>

**二つの元をそれぞれ入れるかどうかで、部分集合は四つに分かれます。**

$u=\varnothing$、$v=\{\varnothing\}$ と書くと、$A=\{u,v\}$ です。$u$ と $v$ は、それぞれ元が 0 個と 1 個なので異なります。

| 選んだ元 | 部分集合 | 波括弧で書いた形 |
| --- | --- | --- |
| なし | `∅` | `∅` |
| `u` だけ | `{u}` | `{∅}` |
| `v` だけ | `{v}` | `{{∅}}` |
| 両方 | `{u, v}` | `{∅, {∅}}` |

よって
$$
\mathcal P(A)=\bigl\{\varnothing,\{\varnothing\},\{\{\varnothing\}\},\{\varnothing,\{\varnothing\}\}\bigr\}.
$$

最後の一つが `A` そのものです。`A ⊆ A` なので `A ∈ 𝒫(A)` です。

**和集合では、各元の中をもう一段調べます。** `u` には元がなく、`v` の元は `∅` 一つです。したがって `⋃ A = {∅}` です。冪集合では、選んだ元をまとめた部分集合一つを、丸ごと一つの元として数えました。

補助教材の `family` は、型をそろえてこの二つの操作を試すために `∅` と `{0}` を元とする `Set (Set ℕ)` を使っています。`⋃₀ family` の元は自然数で、`Set.powerset family` の元は集合族です。

</details>

## 第11問　型付き集合を条件で絞る

第22回第1問で出席者を提出条件で絞りました。`A : Set α` と条件 `P` だけから、どんな集合が作れましたか。

```lean
example {α : Type*} (A : Set α) (P : α → Prop) : ∃ B : Set α, ∀ x : α, x ∈ B ↔ x ∈ A ∧ P x := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 証明を振り返る
`TextII.restrictSet A P` は `x ∈ A ∧ P x` を所属条件とする集合です。`Set α` では、述語を書けばこの集合を直接定義できます。

### Lean での証明

```lean
example {α : Type*} (A : Set α) (P : α → Prop) : ∃ B : Set α, ∀ x : α, x ∈ B ↔ x ∈ A ∧ P x := by
  refine ⟨TextII.restrictSet A P, ?_⟩
  intro x
  rfl
```

</details>

## 第12問　分出で得た対象と元の集合の包含

第11問の条件を抽象的な所属関係 `E` で書くと、条件を満たす対象 `B` の存在はどこから得られるでしょうか。

ここでは述語 `P` 一つについて分出を `hSep` として仮定します。ZFC の分出公理図式を学ぶための表現です。

```lean
example {U : Type*} (E : U → U → Prop) (P : U → Prop) (A : U) (hSep : TextII.SeparationFor E P) : ∃ B : U, TextII.ObjectSubset E B A ∧ (∀ x : U, E x B ↔ E x A ∧ P x) := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 証明を振り返る
分出の仮定で `B` を得ました。`x ∈ B` には `x ∈ A` と `P x` の両方が必要なので、条件をどのように選んでも `B ⊆ A` です。

### Lean での証明

```lean
example {U : Type*} (E : U → U → Prop) (P : U → Prop) (A : U) (hSep : TextII.SeparationFor E P) : ∃ B : U, TextII.ObjectSubset E B A ∧ (∀ x : U, E x B ↔ E x A ∧ P x) := by
  rcases hSep A with ⟨B, hB⟩
  refine ⟨B, ?_, hB⟩
  intro x hx
  exact ((hB x).mp hx).1
```

</details>

## 第13問　分出で Russell の条件を使う

第12問の条件を「自分自身に属さない」に替えると、第22回の Russell の議論から、包含のほかにどんな結論が得られるでしょうか。

```lean
example {U : Type*} (E : U → U → Prop) (hSep : TextII.SeparationFor E (fun x => ¬ E x x)) (A : U) : ∃ R : U, TextII.ObjectSubset E R A ∧ ¬ E R A := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 紙の証明
`A` の中で自分自身に属さない元を分出し、その結果を `R` とします。分出の条件から `R ⊆ A` です。もし `R ∈ A` なら、`R` 自身を代入して `R ∈ R ↔ R ∉ R` を得るので矛盾します。したがって `R ∉ A` です。ここで分出が保証したのは、範囲を `A` に限った `R` の存在です。

### Lean での証明

```lean
example {U : Type*} (E : U → U → Prop) (hSep : TextII.SeparationFor E (fun x => ¬ E x x)) (A : U) : ∃ R : U, TextII.ObjectSubset E R A ∧ ¬ E R A := by
  rcases hSep A with ⟨R, hR⟩
  refine ⟨R, ?_⟩
  exact TextII.boundedRussellBoth E A R hR
```

</details>

## 第14問　分出で共通部分を作る

`A` の元だけを調べるとき、もう一つどんな条件を確認すれば `A ∩ B` を作れるでしょうか。

```lean
example {U : Type*} (E : U → U → Prop) (A B : U) (hSep : TextII.SeparationFor E (fun x => E x B)) : ∃ C : U, ∀ x : U, E x C ↔ E x A ∧ E x B := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 紙の証明
`A` を範囲とし、`B` に属するという条件で分出します。得た集合 `C` に `x` が入るのは、`x ∈ A` と `x ∈ B` がともに成り立つときです。これは共通部分の所属条件です。

### Lean での証明

```lean
example {U : Type*} (E : U → U → Prop) (A B : U) (hSep : TextII.SeparationFor E (fun x => E x B)) : ∃ C : U, ∀ x : U, E x C ↔ E x A ∧ E x B := by
  exact hSep A
```

</details>

## 第15問　分出で差集合を作る

第14問と同じ `A` から出発して、今度は `B` にも入る元を取り除きます。否定を付けるのはどちらの所属条件でしょうか。

```lean
example {U : Type*} (E : U → U → Prop) (A B : U) (hSep : TextII.SeparationFor E (fun x => ¬ E x B)) : ∃ C : U, ∀ x : U, E x C ↔ E x A ∧ ¬ E x B := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 紙の証明
`A` の元を、`B` に属さないという条件で分出します。得た集合に `x` が入るのは、`x ∈ A` かつ `x ∉ B` のときです。`A` への所属はそのままにして、`B` への所属だけを否定しました。

### Lean での証明

```lean
example {U : Type*} (E : U → U → Prop) (A B : U) (hSep : TextII.SeparationFor E (fun x => ¬ E x B)) : ∃ C : U, ∀ x : U, E x C ↔ E x A ∧ ¬ E x B := by
  exact hSep A
```

</details>

## 第16問　一つの集合から空集合を作る

出発点 `A` の中身が分からなくても、そこから一つも元を残さずに分出できるでしょうか。今回は `x ≠ x` を条件にします。

```lean
example {U : Type*} (E : U → U → Prop) (A : U) (hSep : TextII.SeparationFor E (fun x => x ≠ x)) : ∃ e : U, TextII.EmptySpec E e := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 証明を振り返る
`x ≠ x` は、どの `x` についても反射律に反します。`A` が空でも空でなくても元は一つも残りません。第3問で扱った空性を満たす対象の存在が、ここで示せました。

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

## 第17問　恒等対応の値は一つに決まる

分出では元を選別しました。置換では各元に値を対応させ、その値を集めます。一番簡単な対応 `y = x` で、入力を一つ決めると値は何通りありますか。

```lean
example {U : Type*} (x : U) : ∃! y : U, y = x := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 証明を振り返る
`x` 自身が条件を満たし、条件を満たす `y` は必ず `x` に等しくなります。`∃!` の存在と一意性を同じ等式から証明できました。

### Lean での証明

```lean
example {U : Type*} (x : U) : ∃! y : U, y = x := by
  refine ⟨x, rfl, ?_⟩
  intro y hy
  exact hy
```

</details>

## 第18問　集合の各元に恒等対応を適用する

第17問の結果を `A` の各元に適用するとき、入力が `A` に属する証明はどこで必要になるでしょうか。

```lean
example {U : Type*} (E : U → U → Prop) (A : U) : ∀ x : U, E x A → ∃! y : U, y = x := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 証明を振り返る
第17問の一意存在はすべての入力で成り立つので、`hx : E x A` を使わずに証明できます。`A` の元に限って述べ直すと、置換に渡す前提の形になります。

### Lean での証明

```lean
example {U : Type*} (E : U → U → Prop) (A : U) : ∀ x : U, E x A → ∃! y : U, y = x := by
  intro x hx
  exact TextII.identityUnique x
```

</details>

## 第19問　置換で恒等対応の値全体を作る

第18問で出力が一つに決まると分かりました。その値を集めると、元の `A` との間にどのような関係が生まれますか。

`TextII.ReplacementFor E F` は関係 `F` 一つに対する置換の仮定です。今回は `F x y` を `y = x` とします。

```lean
example {U : Type*} (E : U → U → Prop) (hRep : TextII.ReplacementFor E (fun x y => y = x)) (A : U) : ∃ B : U, ∀ y : U, E y B ↔ E y A := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 証明を振り返る
値全体 `B` の元は、必ず `A` のある元に等しくなります。逆に `A` の各元は自分自身の値として `B` に現れます。ここまでで所属条件が一致し、さらに外延性を仮定すれば `B = A` とも言えます。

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

## 第20問　型付き集合で写像の像を作る

第19問で値を集めた操作に、型付きの写像 `f : α → β` ではどの集合演算が対応するでしょうか。

```lean
example {α β : Type*} (A : Set α) (f : α → β) : ∃ B : Set β, ∀ y : β, y ∈ B ↔ ∃ x ∈ A, f x = y := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 証明を振り返る
`f '' A` は、`A` の元から届くという条件を終域 `β` の上で書いた集合です。この型付きの像の構成だけで、抽象的な `E` に対する置換の仮定が導かれるわけではありません。

### Lean での証明

```lean
example {α β : Type*} (A : Set α) (f : α → β) : ∃ B : Set β, ∀ y : β, y ∈ B ↔ ∃ x ∈ A, f x = y := by
  refine ⟨f '' A, ?_⟩
  intro y
  rfl
```

</details>

## 第21問　後者は元の集合自身を含む

`x` に、その `x` 自身を一つの元として付け加えた `x ∪ {x}` を「後者」と呼びます。`x` が空の場合にも、後者には必ずどんな元が入るでしょうか。

```lean
example {U : Type*} (E : U → U → Prop) (x s : U) (hs : TextII.SuccessorSpec E x s) : E x s := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 証明を振り返る
後者への所属には、前からあった元と、今回加えた `x` 自身という二通りの理由があります。等号の方を選べば、`x ∈ x` に頼らずに `x ∈ s` が分かります。

### Lean での証明

```lean
example {U : Type*} (E : U → U → Prop) (x s : U) (hs : TextII.SuccessorSpec E x s) : E x s := by
  apply (hs x).mpr
  right
  rfl
```

</details>

## 第22問　無限公理から空集合を取り出す

第21問の操作を繰り返せる集合に、出発点も入っているとしたら、何が直ちに取り出せるでしょうか。

今回の `TextII.InfinityAxiom E` は、空集合を元に持ち、後者を取る操作で閉じた `I` の存在を仮定します。最小のそのような集合を指定する条件は含めていません。

```lean
example {U : Type*} (E : U → U → Prop) (hInf : TextII.InfinityAxiom E) : ∃ e : U, TextII.EmptySpec E e := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 証明を振り返る
この形の無限公理では、`I` と空集合 `e` が一緒に与えられます。`e` と空性の証明を組にすれば、後者についての条件を使う前に目的が達成できます。

### Lean での証明

```lean
example {U : Type*} (E : U → U → Prop) (hInf : TextII.InfinityAxiom E) : ∃ e : U, TextII.EmptySpec E e := by
  rcases hInf with ⟨I, e, he, heI, hStep⟩
  exact ⟨e, he⟩
```

</details>

## 第23問　無限公理で最初の後者を得る

第22問では使わなかった「後者を取っても `I` にとどまる」という条件を、最初の元に適用すると何が得られますか。

```lean
example {U : Type*} (E : U → U → Prop) (hInf : TextII.InfinityAxiom E) : ∃ I e s : U, TextII.EmptySpec E e ∧ E e I ∧ E s I ∧ TextII.SuccessorSpec E e s := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 証明を振り返る
`e ∈ I` と後者についての条件から、`I` の中に `e` の後者 `s` を取れます。`e` は空なので、`s` の元になれるのは `e` 自身だけです。したがって `s` は集合で書くと `{∅}` に当たります。

### Lean での証明

```lean
example {U : Type*} (E : U → U → Prop) (hInf : TextII.InfinityAxiom E) : ∃ I e s : U, TextII.EmptySpec E e ∧ E e I ∧ E s I ∧ TextII.SuccessorSpec E e s := by
  rcases hInf with ⟨I, e, he, heI, hStep⟩
  rcases hStep e heI with ⟨s, hsI, hs⟩
  exact ⟨I, e, s, he, heI, hsI, hs⟩
```

</details>

### 紙で考える課題

`0 = ∅` とし、`x` の後者を `x ∪ {x}` とします。`1`、`2`、`3` を順に作り、`0` から `3` までの各集合の元をすべて挙げてください。`2` と `{2}` にはそれぞれ何個の元がありますか。

<details>
<summary>紙の課題の解答例を開く</summary>

**一段進むたびに、これまでの元を残し、直前の集合そのものを加えます。**

| 数 | 後者を作る操作 | 元の一覧 | 元の個数 |
| --- | --- | --- | --- |
| `0` | 初めに `∅` と決めます | なし | 0 |
| `1` | `0 ∪ {0}` | `0` | 1 |
| `2` | `1 ∪ {1}` | `0, 1` | 2 |
| `3` | `2 ∪ {2}` | `0, 1, 2` | 3 |

空集合だけで書くと、`1 = {∅}`、`2 = {∅, {∅}}`、`3 = {∅, {∅}, {∅, {∅}}}` です。`2` には `0` と `1` の二つが入ります。`{2}` の元は `2` 一つです。

![後者を取ると、0 の空の行から、1 の行には 0、2 の行には 0 と 1、3 の行には 0 と 1 と 2 が並びます。各行の最後が新しい元です。](world23-successor.svg)

補助教材の `below a b` は `a < b` を表します。`y < n + 1 ↔ y < n ∨ y = n` を示すと、表の「残す」と「加える」が `TextII.SuccessorSpec` に対応します。ここではすでにある自然数で所属を表現しました。[第25回](world25.md)では、集合から出発して自然数の構成を考えます。

</details>

## 第24問　無限公理で範囲を取り、分出で空集合を作る

第22問で取り出した空集合を使わずに、第16問の分出をどこで行えるでしょうか。

今回は無限公理から分出の範囲だけを借ります。通常ルールでは、第22問の `TextII.infinityGivesEmpty` はこの問で使えません。

```lean
example {U : Type*} (E : U → U → Prop) (hInf : TextII.InfinityAxiom E) (hSep : TextII.SeparationFor E (fun x => x ≠ x)) : ∃ e : U, TextII.EmptySpec E e := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 証明を振り返る
`rcases hInf with ⟨I, -⟩` の `-` は、`I` 以外の情報を捨てる印です。`I` の中で `x ≠ x` を条件に分出しました。第22問と結論は同じですが、空性を保証したのは第16問で確かめた条件です。

### Lean での証明

```lean
example {U : Type*} (E : U → U → Prop) (hInf : TextII.InfinityAxiom E) (hSep : TextII.SeparationFor E (fun x => x ≠ x)) : ∃ e : U, TextII.EmptySpec E e := by
  rcases hInf with ⟨I, -⟩
  exact TextII.emptyExistsFromSeparation E I hSep
```

`hInf` 自体に空集合の情報も含まれます。これを取り出す方法は第22問で学びました。この問の練習では、`hSep` を使って空集合を作る手順を追いましょう。

</details>

## 第25問　空集合の存在と一意性を合わせる

第24問で作った空集合は、出発点や作り方で変わるでしょうか。第3問の外延性をどの段階で使うか考えましょう。

```lean
example {U : Type*} (E : U → U → Prop) (hExt : TextII.Extensional E) (hInf : TextII.InfinityAxiom E) (hSep : TextII.SeparationFor E (fun x => x ≠ x)) : ∃! e : U, TextII.EmptySpec E e := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 紙の証明
無限公理で範囲を取り、分出で空の対象 `e` を作ります。別の対象 `b` も空なら、どの対象についても `b` と `e` への所属は同値です。外延性により `b = e` です。これで存在と一意性の両方が分かりました。

### Lean での証明

```lean
example {U : Type*} (E : U → U → Prop) (hExt : TextII.Extensional E) (hInf : TextII.InfinityAxiom E) (hSep : TextII.SeparationFor E (fun x => x ≠ x)) : ∃! e : U, TextII.EmptySpec E e := by
  rcases TextII.emptyViaInfinitySeparation E hInf hSep with ⟨e, he⟩
  refine ⟨e, he, ?_⟩
  intro b hb
  exact TextII.emptyUnique E hExt b e hb he
```

</details>

## 第26問　正則性公理が保証する元

空でない集合 `A` の元を一つ選びます。その元の中に、`A` の元が一つも入っていないように選べるでしょうか。正則性公理はそのような元の存在を保証します。

```lean
example {U : Type*} (E : U → U → Prop) (hFound : TextII.FoundationAxiom E) (A : U) (hA : ∃ x : U, E x A) : ∃ x : U, E x A ∧ ∀ y : U, E y x → ¬ E y A := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 証明を振り返る
`hA` は `A` に元があるという証明です。正則性によって得た `x ∈ A` に対し、`y ∈ x` なら `y ∉ A` です。ここで空なのは `x` と `A` の共通部分です。

### Lean での証明

```lean
example {U : Type*} (E : U → U → Prop) (hFound : TextII.FoundationAxiom E) (A : U) (hA : ∃ x : U, E x A) : ∃ x : U, E x A ∧ ∀ y : U, E y x → ¬ E y A := by
  exact hFound A hA
```

</details>

## 第27問　一点集合に正則性を使って自己所属を否定する

もし `x ∈ x` なら、第5問で作った一点集合 `{x}` に第26問を適用すると何が起こりますか。

```lean
example {U : Type*} (E : U → U → Prop) (hPair : TextII.PairAxiom E) (hFound : TextII.FoundationAxiom E) (x : U) : ¬ E x x := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 証明を振り返る
一点集合の元は `x` だけです。正則性から、その `x` は `{x}` と共通の元を持ちません。ところが `x ∈ x` なら `x` が共通の元です。したがって自己所属は起こりません。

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

## 第28問　正則性で二つの対象の所属循環を否定する

第27問で使った一点集合を対に替えます。`x ∈ y` と `y ∈ x` が同時に成り立つとき、正則性が要求する元をこの対から取れるでしょうか。

```lean
example {U : Type*} (E : U → U → Prop) (hPair : TextII.PairAxiom E) (hFound : TextII.FoundationAxiom E) (x y : U) : ¬ (E x y ∧ E y x) := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 紙の証明
`x ∈ y` と `y ∈ x` を仮定し、対の公理で `C = {x, y}` を作ります。正則性によれば、`C` と共通の元を持たない `z ∈ C` があります。`z = x` なら `y` が、`z = y` なら `x` が共通の元です。どちらでも矛盾するので、二つの所属は両立しません。`x ≠ y` は必要ありません。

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

## 第29問　所属の二元循環を作る組は存在しない

第28問は二つの対象を先に固定しました。循環する組がどこかにあるとだけ言われたら、どう使えばよいでしょうか。

```lean
example {U : Type*} (E : U → U → Prop) (hPair : TextII.PairAxiom E) (hFound : TextII.FoundationAxiom E) : ¬ ∃ x y : U, E x y ∧ E y x := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 証明を振り返る
存在の証明を分けると、対象の組と互いの所属が得られます。第28問はどの組に対してもその連言を否定するので、循環する組は存在しません。

### Lean での証明

```lean
example {U : Type*} (E : U → U → Prop) (hPair : TextII.PairAxiom E) (hFound : TextII.FoundationAxiom E) : ¬ ∃ x y : U, E x y ∧ E y x := by
  intro h
  rcases h with ⟨x, y, hxy⟩
  exact TextII.noTwoCycle E hPair hFound x y hxy
```

</details>

## 第30問　非空の集合の中で所属を下り続けられるか

循環しなくても、`A` のどの元からも所属を一段下りて `A` の中にとどまれるとしたら、正則性と両立するでしょうか。

```lean
example {U : Type*} (E : U → U → Prop) (hFound : TextII.FoundationAxiom E) (A : U) (hA : ∃ x : U, E x A) (hPred : ∀ x : U, E x A → ∃ y : U, E y A ∧ E y x) : False := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 証明を振り返る
正則性が与える元 `x` では、`A` の内部に `y ∈ x` となる `y` は存在しません。一方、`hPred` はこの `x` に対してもそのような `y` を与えます。この一段だけで矛盾します。

### Lean での証明

```lean
example {U : Type*} (E : U → U → Prop) (hFound : TextII.FoundationAxiom E) (A : U) (hA : ∃ x : U, E x A) (hPred : ∀ x : U, E x A → ∃ y : U, E y A ∧ E y x) : False := by
  rcases hFound A hA with ⟨x, hxA, hx⟩
  rcases hPred x hxA with ⟨y, hyA, hyx⟩
  exact hx y hyx hyA
```

</details>

## 第31問　降下列の値から次の項へ進む

`s (n + 1) ∈ s n` が続く列を考えます。列の値全体を表す対象 `X` があるとき、第30問で問題にした「一段下りる」操作をどう実現できますか。

```lean
example {U : Type*} (E : U → U → Prop) (s : ℕ → U) (hStep : ∀ n : ℕ, E (s (n + 1)) (s n)) (X : U) (hX : ∀ z : U, E z X ↔ ∃ n : ℕ, z = s n) : ∀ x : U, E x X → ∃ y : U, E y X ∧ E y x := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 証明を振り返る
`x ∈ X` ならある `n` で `x = s n` です。次の項 `s (n + 1)` も `X` に入り、降下の条件から `x` にも属します。`x` に対応する番号が一意に決まる必要はありません。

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

## 第32問　値全体が集合になる降下列を排除する

第31問の `X` が存在すれば、第30問を使うためにあと何が必要でしょうか。

列の値全体を表す対象の存在は `hRange` として仮定します。ここでは、その存在を置換から導いたとは主張しません。

```lean
example {U : Type*} (E : U → U → Prop) (hFound : TextII.FoundationAxiom E) (s : ℕ → U) (hStep : ∀ n : ℕ, E (s (n + 1)) (s n)) (hRange : ∃ X : U, ∀ z : U, E z X ↔ ∃ n : ℕ, z = s n) : False := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 証明を振り返る
最初の項 `s 0` が入るので `X` は空ではありません。第31問により `X` のどの元からでも内部で一段下りられます。第30問と矛盾するため、正則性のもとでは値全体が一つの対象になる降下列はありません。

### Lean での証明

```lean
example {U : Type*} (E : U → U → Prop) (hFound : TextII.FoundationAxiom E) (s : ℕ → U) (hStep : ∀ n : ℕ, E (s (n + 1)) (s n)) (hRange : ∃ X : U, ∀ z : U, E z X ↔ ∃ n : ℕ, z = s n) : False := by
  rcases hRange with ⟨X, hX⟩
  have hs0 : E (s 0) X := (hX (s 0)).mpr ⟨0, rfl⟩
  have hp : ∀ x : U, E x X → ∃ y : U, E y X ∧ E y x := TextII.descendingRangePred E s hStep X hX
  exact TextII.foundationNoInternalPred E hFound X ⟨s 0, hs0⟩ hp
```

</details>

## 第33問　非空の型から一つ選んで定数関数を作る

終域 `β` に元があるとだけ分かっています。どの入力にも同じ元を返す関数は作れるでしょうか。

`TextII.chooseOne h` は `Classical.choice h` で一つの元を取り出します。まず、出力の型が入力によらない場合を調べます。

```lean
example {α β : Type*} (h : Nonempty β) : Nonempty (α → β) := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 証明を振り返る
模範解答では `Classical.choice` を使い、`β` の元を一つ選んで定数関数を作りました。ここでの結論は非空性という命題なので、先に `rcases h with ⟨b⟩` と分解してから、どの入力にも `b` を返す方法でも示せます。この別解には選択公理は要りません。

### Lean での証明

```lean
example {α β : Type*} (h : Nonempty β) : Nonempty (α → β) := by
  refine ⟨?_⟩
  intro a
  exact TextII.chooseOne h
```

</details>

## 第34問　添字ごとに異なる型から同時に選ぶ

第33問で出力先を一つの型に固定した条件を外します。添字 `i` によって型 `B i` が変わると、同じ値を返す方法をそのまま使えるでしょうか。

`(i : ι) → B i` は、各 `i` でその型に合う値を返す関数の型です。

```lean
example {ι : Type*} (B : ι → Type*) (h : ∀ i, Nonempty (B i)) : Nonempty ((i : ι) → B i) := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 証明を振り返る
どの `i` でも `h i` は `B i` に元があることを保証します。`TextII.chooseOne (h i)` でその元を選び、全添字にわたる一つの関数を作りました。型ごとの非空性から一斉の選び方を得るところで `Classical.choice` を使っています。

### Lean での証明

```lean
example {ι : Type*} (B : ι → Type*) (h : ∀ i, Nonempty (B i)) : Nonempty ((i : ι) → B i) := by
  refine ⟨?_⟩
  intro i
  exact TextII.chooseOne (h i)
```

</details>

## 第35問　共通の規則で候補を選ぶ

各自然数 `n` に候補が二つ、`n` と `n + 1` があります。第34問の一般的な選択の原理に頼らず、すべての添字で通用する規則を一つ書けますか。

```lean
example : ∃ c : ℕ → ℕ, ∀ n, c n = n ∨ c n = n + 1 := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 証明を振り返る
例えば恒等写像 `id` は、各 `n` で最初の候補を返します。いつも二番目を取る規則でも構いません。どちらも選び方を式で与えられるので、`Classical.choice` を使いません。

### Lean での証明

```lean
example : ∃ c : ℕ → ℕ, ∀ n, c n = n ∨ c n = n + 1 := by
  refine ⟨id, ?_⟩
  intro n
  exact Or.inl rfl
```

### 第23回のまとめ

#### 存在と一意性

外延性があれば、同じ所属条件を満たす対象は一致します。対・和集合・冪集合の公理は、それぞれの所属条件を満たす対象の存在を保証します。分出はすでにある集合の元を条件で絞り、置換は各入力にただ一つ定まる値を集めます。

#### 空集合と後者

今回の無限公理は、空集合を含み後者を取る操作で閉じた集合の存在を保証します。第22問ではそこから空集合を取り出し、第24問では分出の範囲だけを取りました。どちらの方法でも、空の対象の一意性を保証するのは外延性です。

#### 型と所属

`Set α` では元の型が決まっており、分出や像を所属条件で直接定義できます。任意の関係 `E` に対しては、その条件を表す対象があるという仮定が必要です。分出と置換では、一階の公理図式の考え方を特定の述語や関係について調べました。

#### 正則性と降下列

空でない集合には、その集合と共通の元を持たない元があります。対の公理と合わせると、自己所属も二つの対象の間の所属循環も起こりません。第32問では列の値全体が集合になると仮定し、所属をどこまでも下り続ける列も排除しました。

#### 選択の出番

第33・34問の模範解答は `Classical.choice` を使いました。第33問は非空性の証明を一度分解する方法でも示せます。第34問は型ごとの非空性から同時に値を選び、第35問はすべての添字に共通の規則を式で与えました。

選び方をさらに調べるなら、第19回から分かれる[第24回「選択公理」](world24.md) へ進めます。後者を繰り返して数を作る過程は、この回に続く[第25回「自然数を集合から作る」](world25.md) で学びます。

</details>

### 紙で考える課題

第33〜35問で、元を選ぶ情報はどこから来ましたか。Russell のたとえにならい、左右を見分けられる靴の組と、二つを区別する目印も順序も与えられていない靴下の組を比べます。各組から一つずつ選ぶとき、組が有限の場合と、任意に多くある場合に分けて考えましょう。

<details>
<summary>紙の課題の解答例を開く</summary>

**一度取り出すこと、全体にわたって選ぶこと、選び方を指定することを区別します。**

| 問題 | 与えられた情報 | どのように関数を得るか |
| --- | --- | --- |
| 第33問 | 一つの型 `β` に元がある | その元をどの入力にも返せます。 |
| 第34問 | 型 `B i` はどれも非空 | 各 `i` に合う元を一斉に選んで一つの関数にします。 |
| 第35問 | `n` ごとの候補は `n` と `n + 1` | `id` なら常に前者、`Nat.succ` なら常に後者を返せます。 |

**靴の場合**は、どの組からも左靴を取るという共通の規則があります。組がいくつあっても同じ規則を使えます。これは第35問に対応します。

**靴下の場合**も一組には別々の二つの品物が入っています。左右や順序など、一方を指定する情報が与えられていないとします。組が有限個なら、一組ずつ取り出して選び、残りについて同じことを繰り返せます。有限個についての帰納法で選択関数の存在を示せます。

任意の族については、各組に候補があることから、全組に同時に値を割り当てる一つの関数を作る段階が問題になります。第34問のように非空性だけから任意の非空集合族でこれを保証するのが選択公理です。二つずつの組に限った選択はその特別な場合です。個々の無限の族で共通規則が見つかれば、その族では規則を直接使えます。

**Lean での確認**　模範解答の第33・34問は `TextII.chooseOne` を通じて `Classical.choice` を使います。第33問の結論は `Nonempty (α → β)` という命題です。`rcases h with ⟨b⟩` で一度だけ `b` を取り出し、定数関数の存在を示す別解もあります。補助教材で `constantByChoice` と `constantByCases` を比べてください。第35問の `TextII.explicitChoice` と別解 `explicitNext` にも選択公理は要りません。

[第24回「選択公理」](world24.md)では、有限個の組や、条件から選び方が決まる例をさらに扱います。

</details>
