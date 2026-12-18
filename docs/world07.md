# 第7回　集合演算

[学習ルート](curriculum.md)　｜　[教材トップ](../README.md)

全20問。和集合や共通部分の等式を元ごとの推論で証明することが目標です。各問の解答は必要なときだけ開いてください。

[通常の Lean で試す補充教材](../Test/World07Calc.lean)

## 第1問　和集合の定義

和集合は少なくとも一方に属する元の集合です。両方に属する場合も含みます。Leanでは所属条件と右辺の選言は定義上同じです。

```lean
example {α : Type*} (A B : Set α) (x : α) : x ∈ A ∪ B ↔ x ∈ A ∨ x ∈ B := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 証明を振り返る
和集合は二つの所属の選言に対応します。A と B の両方に属する元も「少なくとも一方」という条件を満たします。

### Lean での証明

```lean
example {α : Type*} (A B : Set α) (x : α) : x ∈ A ∪ B ↔ x ∈ A ∨ x ∈ B := by
  rfl
```

</details>

## 第2問　共通部分の定義

共通部分は両方に属する元の集合です。前問と比較しましょう。

左側から右側を導くときと、右側から左側を導くときで、使える仮定はどう変わるでしょうか。

```lean
example {α : Type*} (A B : Set α) (x : α) : x ∈ A ∩ B ↔ x ∈ A ∧ x ∈ B := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 証明を振り返る
共通部分に入るには二つの所属が同時に必要です。一方だけを知っている段階では、まだ共通部分への所属は結論できません。

### Lean での証明

```lean
example {α : Type*} (A B : Set α) (x : α) : x ∈ A ∩ B ↔ x ∈ A ∧ x ∈ B := by
  rfl
```

</details>

## 第3問　和集合への所属

A に属することから和集合への所属を示します。B に属さないことを示す必要はありません。

式を整理して `x ∈ A ∨ x ∈ B` という形で考えてみましょう。

```lean
example {α : Type*} (A B : Set α) (x : α) (hx : x ∈ A) : x ∈ A ∪ B := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 証明を振り返る
x が A に属する時点で、和集合の二つの入口のうち一つが使えます。B に入るかどうかで場合を分ける必要はありません。

### Lean での証明

```lean
example {α : Type*} (A B : Set α) (x : α) (hx : x ∈ A) : x ∈ A ∪ B := by
  change x ∈ A ∨ x ∈ B
  left
  exact hx
```

</details>

## 第4問　共通部分への所属

共通部分への所属には両方の所属条件が必要です。

式を整理して `x ∈ A ∧ x ∈ B` という形で考えてみましょう。

```lean
example {α : Type*} (A B : Set α) (x : α) (ha : x ∈ A) (hb : x ∈ B) : x ∈ A ∩ B := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 証明を振り返る
x が A に属する証明と B に属する証明がそろうと、両方に属する証明を組にできます。順序は共通部分の左右に対応します。

### Lean での証明

```lean
example {α : Type*} (A B : Set α) (x : α) (ha : x ∈ A) (hb : x ∈ B) : x ∈ A ∩ B := by
  change x ∈ A ∧ x ∈ B
  exact ⟨ha, hb⟩
```

</details>

## 第5問　共通部分の所属を分解する

今度は共通部分への所属が仮定にあります。連言の分解を思い出しましょう。

ここで示すのは `x ∈ A` です。

```lean
example {α : Type*} (A B : Set α) (x : α) (hx : x ∈ A ∩ B) : x ∈ A := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 証明を振り返る
共通部分への所属から一方の集合への所属を得るときには、組になった証明の片方だけを選べます。同じ理由で B への所属も得られます。

### Lean での証明

```lean
example {α : Type*} (A B : Set α) (x : α) (hx : x ∈ A ∩ B) : x ∈ A := by
  change x ∈ A ∧ x ∈ B at hx
  rcases hx with ⟨ha, hb⟩
  exact ha
```

</details>

## 第6問　共通部分は元の集合の部分集合

包含の定義は、左の任意の元が右にも属することです。

左側から任意の元を一つ取り、右側の所属条件を満たすことを確かめましょう。

```lean
example {α : Type*} (A B : Set α) : A ∩ B ⊆ A := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 証明を振り返る
A と B の双方に入る元は、必ず A に入ります。この包含が等号になるのは A の元がすべて B にも入る場合です。

### Lean での証明

```lean
example {α : Type*} (A B : Set α) : A ∩ B ⊆ A := by
  intro x hx
  rcases hx with ⟨ha, hb⟩
  exact ha
```

</details>

## 第7問　元の集合は和集合の部分集合

前問と対になる包含です。和集合には A の元がすべて含まれます。

左側から任意の元を一つ取り、右側の所属条件を満たすことを確かめましょう。

```lean
example {α : Type*} (A B : Set α) : A ⊆ A ∪ B := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 証明を振り返る
A の元は必ず和集合に残ります。B にしか属さない元があれば和集合の方が真に大きくなり、B ⊆ A なら和集合は A と一致します。

### Lean での証明

```lean
example {α : Type*} (A B : Set α) : A ⊆ A ∪ B := by
  intro x hx
  left
  exact hx
```

</details>

## 第8問　差集合の定義

差集合は A に属し B に属さない元の集合です。引き算とは異なり、所属と非所属を組み合わせます。

```lean
example {α : Type*} (A B : Set α) (x : α) : x ∈ A \ B ↔ x ∈ A ∧ x ∉ B := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 証明を振り返る
A から B を除くと、A の元のうち B に入らなかったものが残ります。B に入らないというだけでは、もともと A にあったことは保証されません。

### Lean での証明

```lean
example {α : Type*} (A B : Set α) (x : α) : x ∈ A \ B ↔ x ∈ A ∧ x ∉ B := by
  rfl
```

</details>

## 第9問　差集合は元の集合の部分集合

B に属さない条件を取り出しても、今回の目標には使う必要がありません。

左側から任意の元を一つ取り、右側の所属条件を満たすことを確かめましょう。

```lean
example {α : Type*} (A B : Set α) : A \ B ⊆ A := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 証明を振り返る
差集合を作るとき、A にあった元の一部は除かれますが、新しい元は加わりません。そこで差集合は常に A に含まれます。

### Lean での証明

```lean
example {α : Type*} (A B : Set α) : A \ B ⊆ A := by
  intro x hx
  rcases hx with ⟨ha, hnb⟩
  exact ha
```

</details>

## 第10問　型全体に対する補集合

Lean の Aᶜ は型 α 全体に対する補集合です。任意の全体集合 U に対する補集合は U ∖ A（Lean のバックスラッシュ記号）で表します。

```lean
example {α : Type*} (A : Set α) (x : α) : x ∈ Aᶜ ↔ x ∉ A := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 証明を振り返る
全体集合を意識してください。型全体に対する補集合と、任意の U に関する相対補集合は一般に異なります。

### Lean での証明

```lean
example {α : Type*} (A : Set α) (x : α) : x ∈ Aᶜ ↔ x ∉ A := by
  rfl
```

</details>

## 第11問　全体型と相対補集合

第4回第19問で導入した全体集合 `Set.univ` を思い出しましょう。型 `α` のどの元もこの集合に属するので、所属条件は `True` です。集合の外延性を使って、差集合と補集合の所属条件を比べましょう。

```lean
example {α : Type*} (A : Set α) : (Set.univ : Set α) \ A = Aᶜ := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 証明を振り返る
型全体のどの元も全体集合に入ります。全体集合から A を引いたときに残る条件は、ただ一つ、A に属さないことです。

### Lean での証明

```lean
example {α : Type*} (A : Set α) : (Set.univ : Set α) \ A = Aᶜ := by
  ext x
  change (True ∧ x ∉ A) ↔ x ∉ A
  constructor
  intro h
  exact h.2
  intro h
  exact ⟨True.intro, h⟩
```

</details>

## 第12問　相対補集合のDe Morgan：和集合の否定

De Morgan の法則の第一式。任意の全体集合 U に対して証明します。x ∈ U を両辺に保持し、選言の否定を扱います。A,B が U の部分集合であるという追加仮定は不要です。

```lean
example {α : Type*} (U A B : Set α) : U \ (A ∪ B) = (U \ A) ∩ (U \ B) := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 紙の証明
左辺の元は U に属し、A にも B にも属しません。よって U から A を除いた集合と U から B を除いた集合の両方に入ります。逆にその二条件があれば U に属し、A と B の和集合には入りません。

### Lean での証明

```lean
example {α : Type*} (U A B : Set α) : U \ (A ∪ B) = (U \ A) ∩ (U \ B) := by
  ext x
  simp only [Set.mem_sdiff, Set.mem_union, Set.mem_inter_iff]
  constructor
  intro h
  rcases h with ⟨hu, hn⟩
  constructor
  refine ⟨hu, ?_⟩
  intro ha
  exact hn (Or.inl ha)
  refine ⟨hu, ?_⟩
  intro hb
  exact hn (Or.inr hb)
  intro h
  rcases h with ⟨⟨hu, hna⟩, ⟨_, hnb⟩⟩
  refine ⟨hu, ?_⟩
  intro hab
  rcases hab with ha | hb
  apply hna
  exact ha
  apply hnb
  exact hb
```

</details>

## 第13問　相対補集合のDe Morgan：共通部分の否定

De Morgan の法則の第二式。順方向は一般の所属命題の真偽で場合分けするため古典論理を使います。

この問題ではあらかじめ古典論理による場合分けを使えるようにしています。

```lean
example {α : Type*} (U A B : Set α) : U \ (A ∩ B) = (U \ A) ∪ (U \ B) := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 紙の証明
U の元が A と B の両方に属することを否定すると、少なくとも一方に属しません。これで右辺のいずれかに属します。逆に一方に属さなければ、両方に属することはできません。

### Lean での証明

```lean
example {α : Type*} (U A B : Set α) : U \ (A ∩ B) = (U \ A) ∪ (U \ B) := by
  classical
  ext x
  simp only [Set.mem_sdiff, Set.mem_union, Set.mem_inter_iff]
  constructor
  intro h
  rcases h with ⟨hu, hn⟩
  by_cases ha : x ∈ A
  right
  refine ⟨hu, ?_⟩
  intro hb
  exact hn ⟨ha, hb⟩
  left
  exact ⟨hu, ha⟩
  intro h
  rcases h with ⟨hu, hna⟩ | ⟨hu, hnb⟩
  refine ⟨hu, ?_⟩
  intro hab
  exact hna hab.1
  refine ⟨hu, ?_⟩
  intro hab
  exact hnb hab.2
```

</details>

## 第14問　論理版De Morganを補集合に応用する

前二問は任意の U に関する補集合でした。ここでは型全体に対する二つの法則を、すでに第2ワールドで証明した論理版の定理で示します。

```lean
example {α : Type*} (A B : Set α) : (A ∪ B)ᶜ = Aᶜ ∩ Bᶜ ∧ (A ∩ B)ᶜ = Aᶜ ∪ Bᶜ := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 証明を振り返る
集合版の法則は、外延性と論理版の法則から導けます。第二式は利用した定理を通じて古典論理に依存します。

### Lean での証明

```lean
example {α : Type*} (A B : Set α) : (A ∪ B)ᶜ = Aᶜ ∩ Bᶜ ∧ (A ∩ B)ᶜ = Aᶜ ∪ Bᶜ := by
  constructor
  ext x
  exact TextII.deMorganOr (x ∈ A) (x ∈ B)
  ext x
  exact TextII.deMorganAnd (x ∈ A) (x ∈ B)
```

</details>

## 第15問　分配法則：共通部分が外側

分配法則の第一式。連言が選言に分配されることを集合に適用します。

任意の元を一つ選び、左右の集合への所属が同じ条件になるかを調べましょう。

```lean
example {α : Type*} (A B C : Set α) : A ∩ (B ∪ C) = (A ∩ B) ∪ (A ∩ C) := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 紙の証明
x が A に属し、さらに B または C に属するとします。B の場合には A と B の共通部分、C の場合には A と C の共通部分に属します。逆はどちらの場合も A への所属を取り出せます。

### Lean での証明

```lean
example {α : Type*} (A B C : Set α) : A ∩ (B ∪ C) = (A ∩ B) ∪ (A ∩ C) := by
  ext x
  simp only [Set.mem_inter_iff, Set.mem_union]
  constructor
  intro h
  rcases h with ⟨ha, hbc⟩
  rcases hbc with hb | hc
  left
  exact ⟨ha, hb⟩
  right
  exact ⟨ha, hc⟩
  intro h
  rcases h with ⟨ha, hb⟩ | ⟨ha, hc⟩
  exact ⟨ha, Or.inl hb⟩
  exact ⟨ha, Or.inr hc⟩
```

</details>

## 第16問　分配法則：和集合が外側

分配法則の第二式。このゲームの構成的な別証明を採用します。与えられた選言を分解すれば、一般の排中律を利用する必要はありません。

```lean
example {α : Type*} (A B C : Set α) : A ∪ (B ∩ C) = (A ∪ B) ∩ (A ∪ C) := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 紙の証明
x が A に入れば二つの和集合の両方に入ります。B と C に入る場合も同じです。逆に両方の和集合に入るとき、A に入らないなら B と C の両方に入る必要があります。

### Lean での証明

```lean
example {α : Type*} (A B C : Set α) : A ∪ (B ∩ C) = (A ∪ B) ∩ (A ∪ C) := by
  ext x
  simp only [Set.mem_inter_iff, Set.mem_union]
  constructor
  intro h
  rcases h with ha | ⟨hb, hc⟩
  exact ⟨Or.inl ha, Or.inl ha⟩
  exact ⟨Or.inr hb, Or.inr hc⟩
  intro h
  rcases h with ⟨hab, hac⟩
  rcases hab with ha | hb
  exact Or.inl ha
  rcases hac with ha | hc
  exact Or.inl ha
  exact Or.inr ⟨hb, hc⟩
```

</details>

## 第17問　対称差：どちらか一方だけに属する

対称差は (A ∖ B) ∪ (B ∖ A) です。`TextII.symDiffLocal` はこの定義をそのまま表す講義用の集合です。両方に属する元は対称差には含まれません。

```lean
example {α : Type*} (A B : Set α) (x : α) : x ∈ TextII.symDiffLocal A B ↔ (x ∈ A ∧ x ∉ B) ∨ (x ∈ B ∧ x ∉ A) := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 証明を振り返る
対称差には A だけの元と B だけの元が入り、両方に共通する元は入りません。通常の和集合から共通部分を取り除いたものと考えることもできます。

### Lean での証明

```lean
example {α : Type*} (A B : Set α) (x : α) : x ∈ TextII.symDiffLocal A B ↔ (x ∈ A ∧ x ∉ B) ∨ (x ∈ B ∧ x ∉ A) := by
  rfl
```

</details>

## 第18問　対称差が空集合であるための必要十分条件

対称差が空なら、A だけに属する元も B だけに属する元もありません。順方向では背理法で所属を示し、逆方向では等しい集合の差が空であることを示します。選言の証明 h に対して `h.elim` に二つの枝の処理を順に渡せます。どちらの枝も所属とその否定の組 p なので、`p.2 p.1` で矛盾が出ます。

この問題ではあらかじめ古典論理による場合分けを使えるようにしています。

```lean
example {α : Type*} (A B : Set α) : TextII.symDiffLocal A B = ∅ ↔ A = B := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 紙の証明
対称差が空なら、一方だけに属する元がありません。したがって両方向の包含が成り立ち、二集合は等しくなります。逆に等しい二集合で、一方だけに属する元はありません。

### Lean での証明

```lean
example {α : Type*} (A B : Set α) : TextII.symDiffLocal A B = ∅ ↔ A = B := by
  classical
  constructor
  intro h
  ext x
  constructor
  intro ha
  by_contra hnb
  have hx : x ∈ TextII.symDiffLocal A B := Or.inl ⟨ha, hnb⟩
  rw [h] at hx
  exact hx
  intro hb
  by_contra hna
  have hx : x ∈ TextII.symDiffLocal A B := Or.inr ⟨hb, hna⟩
  rw [h] at hx
  exact hx
  intro h
  subst B
  ext x
  constructor
  intro hx
  exact hx.elim (fun h => h.2 h.1) (fun h => h.2 h.1)
  intro hf
  exact False.elim hf
```

</details>

## 第19問　和集合を引く差集合

まず紙で所属条件を展開しましょう。第12問と同じ構造ですが、今回は論理版De Morganの法則を明示的に使い、同値変形を一段ずつ追います。

```lean
example {α : Type*} (A B C : Set α) : A \ (B ∪ C) = (A \ B) ∩ (A \ C) := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 紙の証明
x が左辺に入るとは、A に属し、B または C に属することがないという意味です。De Morgan の法則により、これは A に属し B にも C にも属さないことです。この条件を二つに分けると右辺への所属と一致します。

### Lean での証明

```lean
example {α : Type*} (A B C : Set α) : A \ (B ∪ C) = (A \ B) ∩ (A \ C) := by
  ext x
  simp only [Set.mem_sdiff, Set.mem_union, Set.mem_inter_iff]
  rw [TextII.deMorganOr (x ∈ B) (x ∈ C)]
  constructor
  intro h
  rcases h with ⟨ha, hnb, hnc⟩
  exact ⟨⟨ha, hnb⟩, ⟨ha, hnc⟩⟩
  intro h
  rcases h with ⟨⟨ha, hnb⟩, ⟨_, hnc⟩⟩
  exact ⟨ha, hnb, hnc⟩
```

</details>

## 第20問　一般の定理を再利用する

前問と同じ命題を、今度は第12問の一般定理から導きます。相対補集合の全体集合 U に何を代入すればよいか考えてください。

```lean
example {α : Type*} (A B C : Set α) : A \ (B ∪ C) = (A \ B) ∩ (A \ C) := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 紙の証明
全体集合を U とする相対補集合の公式で U に A、残る二集合に B と C を代入します。得られる等式が求める結論です。このように全称命題は具体的な場合にそのまま使えます。

### Lean での証明

```lean
example {α : Type*} (A B C : Set α) : A \ (B ∪ C) = (A \ B) ∩ (A \ C) := by
  exact TextII.relativeDeMorganUnion A B C
```

</details>
