# 第7回　集合演算

[学習ルート](curriculum.md)　｜　[教材トップ](../README.md)

A と B の両方に入っている元は、和集合にも入るでしょうか。

全20問。集合演算の等式を元ごとの推論で証明し、既に示した定理を組み合わせることが目標です。各問の解答は必要なときだけ開いてください。

[通常の Lean で試す補充教材](../Test/World07Calc.lean)

## 第1問　和集合の定義

和集合は少なくとも一方に属する元の集合です。A と B の両方に属する元は、和集合に入るでしょうか。第2回で学んだ選言の意味を思い出しましょう。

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

共通部分は二つの集合の両方に属する元を集めます。A にだけ属する元は共通部分にも入るでしょうか。第1問の和集合の条件 `∨` と、共通部分の条件 `∧` を比べてください。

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

第1問の和集合の定義を具体的な所属の証明に使います。x は A に属していますが、B に入るかどうかはまだ分かっていません。これだけで和集合に入れるでしょうか。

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

第2問の共通部分の定義を使う練習です。二つの所属の証明が手元にあります。第2回で学んだ連言の組み立て方を思い出しましょう。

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

第4問では二つの所属の証明を組にしました。今度は共通部分への所属から、その組を取り出します。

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

第5問では一つの元について共通部分への所属を使いました。今度は同じ考え方を第6回の包含の定義に結び付けます。この包含が等号になるのはどんな場合でしょうか。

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

第6問と対になる包含です。第3問の証明を、A の任意の元に適用しましょう。和集合を作るとき、A にあった元は失われるでしょうか。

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

差集合 A ∖ B は A の元から B に属する元を除いた集合です。B に入っていない元でも、A に属していなければ差集合に入るでしょうか。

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

第8問の差集合の定義を包含に使います。差集合に残った元にはどんな条件があり、そのうちどれが目的の所属を示すのに役立つでしょうか。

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

Lean の `Aᶜ` は型 α 全体に対する補集合です。任意の全体集合 U に対しては差集合 `U ∖ A` を使います。A に入らない元でも U に入らなければ、二種類の補集合への所属は同じでしょうか。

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

### 紙で考える課題

型を自然数全体 ℕ とし、U = {1, 2, 3}、A = {1} とします。型全体に対する補集合 Aᶜ と U ∖ A をそれぞれ書き出しましょう。0 はどちらに入りますか。

<details>
<summary>紙の課題の解答例を開く</summary>

Aᶜ は 1 以外のすべての自然数、すなわち {0, 2, 3, 4, …} です。U ∖ A = {2, 3} です。0 は A に属さないので Aᶜ には入りますが、U に属さないので U ∖ A には入りません。補集合を取るときの基準を明示する必要があります。

</details>

## 第12問　相対補集合のDe Morgan：和集合の否定

和集合を U から除く場合の De Morgan の法則です。x ∈ U を保ちながら、選言の否定を扱います。A と B が U の部分集合であるという追加仮定は不要です。

ゴールの表示では括弧が省かれ、右辺が `U \ A ∩ (U \ B)` となります。差集合と共通部分は同じ優先順位で左から結合し、和集合より先に結合します。これは `(U \ A) ∩ (U \ B)` と同じ式です。入力するときは括弧を付けて構いません。

```lean
example {α : Type*} (U A B : Set α) : U \ (A ∪ B) = (U \ A) ∩ (U \ B) := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 紙の証明
左辺の元は U に属し、A にも B にも属しません。よって U から A を除いた集合と U から B を除いた集合の両方に入ります。逆に右辺の二条件から U への所属が分かり、和集合に属すると仮定すれば、A の場合も B の場合も矛盾します。どちらの向きも排中律を使わずに示せます。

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

共通部分を U から除く場合の De Morgan の法則です。第12問と異なり、連言の否定から少なくとも一方の否定を得る向きで `by_cases` による排中律を使います。第2回第7問を思い出しましょう。

```lean
example {α : Type*} (U A B : Set α) : U \ (A ∩ B) = (U \ A) ∪ (U \ B) := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 紙の証明
U の元が A と B の両方に属することを否定します。順方向では `by_cases` で A に属するかを分け、属する場合は B に属すると矛盾し、属さない場合はそのまま A を除いた集合に入ります。この段階で排中律を使っています。逆向きは、A または B への非所属の証明が既にあるので、両方に属するという仮定と矛盾させればよく、排中律は不要です。

### Lean での証明

```lean
example {α : Type*} (U A B : Set α) : U \ (A ∩ B) = (U \ A) ∪ (U \ B) := by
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

### 紙で考える課題

第13問の等式の左右への所属から、どの向きで排中律を使ったかを説明しましょう。第12問ではなぜ不要だったのでしょうか。

<details>
<summary>紙の課題の解答例を開く</summary>

左辺から右辺を示すとき、U に属し A と B の両方には属さない元について、A に属するかを排中律で分けます。A に属するなら B への非所属が従い、属さないなら A への非所属が得られます。逆向きでは既に A または B への非所属の証明があるので、両方への所属と矛盾させるだけです。第12問の順方向は和集合への非所属から A、B それぞれへの非所属を直接導けます。逆向きは既に与えられた選言の二つの枝を分ければ矛盾するため、いずれの向きにも排中律は不要です。

</details>

## 第14問　論理版De Morganを補集合に応用する

前二問は任意の U に関する補集合でした。ここでは型全体に対する二つの法則を、第2回で証明した論理版の De Morgan の法則から導きます。

```lean
example {α : Type*} (A B : Set α) : (A ∪ B)ᶜ = Aᶜ ∩ Bᶜ ∧ (A ∩ B)ᶜ = Aᶜ ∪ Bᶜ := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 証明を振り返る
集合版の法則は、外延性と論理版の法則から導けます。和集合の補集合の等式には排中律が不要です。共通部分の補集合の等式では、連言の否定から選言を導く向きで利用した論理版の定理を通じて古典論理を使います。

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

外側が共通部分の分配法則です。A への所属という共通条件を、B と C のどちらかに属する場合に配ります。逆向きでは何を取り出せばよいでしょうか。

```lean
example {α : Type*} (A B C : Set α) : A ∩ (B ∪ C) = (A ∩ B) ∪ (A ∩ C) := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 紙の証明
x が A に属し、さらに B または C に属するとします。B の場合は A と B の共通部分に、C の場合は A と C の共通部分に属します。逆に右辺のどちらの共通部分に入っても、A への所属と B または C への所属が得られます。両方向とも与えられた選言を分けるだけで、排中律は不要です。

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

外側が和集合の分配法則です。既に与えられた選言を分けるだけで証明できます。ある命題が真か偽かを一般に決める排中律による場合分けとは区別しましょう。

```lean
example {α : Type*} (A B C : Set α) : A ∪ (B ∩ C) = (A ∪ B) ∩ (A ∪ C) := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 紙の証明
x が A に入れば二つの和集合の両方に入り、B と C に入る場合も両方に入ります。逆に A ∪ B と A ∪ C の両方に属するなら、まず前者の所属を A に入る場合と B に入る場合に分けます。A の枝では結論が従います。B の枝では後者の所属を分け、A の枝なら結論が従い、C の枝なら B と C の両方に属します。ここでは既に証明された選言を分けるだけなので、どちらの向きも排中律は不要です。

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

対称差は (A ∖ B) ∪ (B ∖ A) です。 `TextII.symDiffLocal` はこの定義を表す講義用の集合です。二つの集合の両方に入る元と、片方だけに入る元は、それぞれどうなるでしょうか。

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

対称差が空なら、A だけに属する元も B だけに属する元もありません。順方向では `by_contra` による古典論理の背理法を使います。逆方向では、等しい集合の対称差に属するという仮定を第2回で学んだ `rcases` で二つに分け、矛盾を導きます。

```lean
example {α : Type*} (A B : Set α) : TextII.symDiffLocal A B = ∅ ↔ A = B := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 紙の証明
対称差が空なら、A に入る元が B に入らないと仮定すると、その元が対称差に入って矛盾します。逆の包含も同じ背理法で示し、外延性で等号を得ます。この順方向では `by_contra` を2回用い、排中律を使いました。逆向きは A = B で置き換えると、どちらの差集合への所属も同じ元についての所属と非所属を要求して矛盾します。逆向きには排中律は不要です。

### Lean での証明

```lean
example {α : Type*} (A B : Set α) : TextII.symDiffLocal A B = ∅ ↔ A = B := by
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
  rcases hx with ⟨ha, hna⟩ | hright
  exact hna ha
  rcases hright with ⟨hb, hnb⟩
  exact hnb hb
  intro hf
  exact False.elim hf
```

</details>

### 紙で考える課題

A = {1, 2}、B = {2, 3} とします。対称差を二つの差集合の和として計算し、(A ∪ B) ∖ (A ∩ B) と一致することを確かめましょう。

<details>
<summary>紙の課題の解答例を開く</summary>

A ∖ B = {1}、B ∖ A = {3} なので対称差は {1, 3} です。一方、A ∪ B = {1, 2, 3}、A ∩ B = {2} なので、その差集合も {1, 3} です。2 は両方に属するため、いずれの表現でも取り除かれます。

</details>

## 第19問　二度に分けて差集合を取る

第12問では和集合を除いた集合を二つの差集合の共通部分にしました。今回はまず B を除き、次に C を除く操作をまとめます。所属条件を紙に書き、二つの非所属の条件がどのように並ぶか考えてみましょう。

```lean
example {α : Type*} (A B C : Set α) : (A \ B) \ C = A \ (B ∪ C) := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 紙の証明
左辺に属するには A に属し、B に属さず、C にも属さないことが必要十分です。右辺への所属は A に属し、B と C の和集合に属さないことです。選言の否定についての De Morgan の法則により、右辺も同じ三条件に帰着します。括弧の付け方を変えるだけで両方向が示せ、排中律は不要です。

### Lean での証明

```lean
example {α : Type*} (A B C : Set α) : (A \ B) \ C = A \ (B ∪ C) := by
  ext x
  simp only [Set.mem_sdiff, Set.mem_union]
  rw [TextII.deMorganOr (x ∈ B) (x ∈ C)]
  constructor
  intro h
  rcases h with ⟨⟨ha, hnb⟩, hnc⟩
  exact ⟨ha, hnb, hnc⟩
  intro h
  rcases h with ⟨ha, hnb, hnc⟩
  exact ⟨⟨ha, hnb⟩, hnc⟩
```

</details>

## 第20問　二つの De Morgan の法則をつなぐ

共通部分と和集合が入れ子になった集合を U から除きます。これまでに証明した集合の等式を順に使い、所属条件を毎回展開せずに処理しましょう。まず外側から考えてください。

第12問で説明した優先順位により、右辺が `U \ A ∪ U \ B ∩ (U \ C)` と表示されても、元の括弧付きの式と同じ意味です。

```lean
example {α : Type*} (U A B C : Set α) : U \ (A ∩ (B ∪ C)) = (U \ A) ∪ ((U \ B) ∩ (U \ C)) := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 紙の証明
まず共通部分を除く法則により、U から A を除いた集合と、U から B ∪ C を除いた集合との和集合になります。さらに和集合を除く法則を後者に適用すると、右辺が得られます。最初の書き換えの根拠となる第13問の定理が古典論理に依存し、二番目の定理は排中律を使いません。

### Lean での証明

```lean
example {α : Type*} (U A B C : Set α) : U \ (A ∩ (B ∪ C)) = (U \ A) ∪ ((U \ B) ∩ (U \ C)) := by
  rw [TextII.relativeDeMorganInter U A (B ∪ C)]
  rw [TextII.relativeDeMorganUnion U B C]
```

### 第7回のまとめ

#### 集合演算と論理

両方に属する元も和集合に入ります。和集合への所属は選言（∨）、共通部分への所属は連言（∧）です。差集合への所属は左側への所属と右側への非所属の連言、補集合への所属は元の集合への所属の否定（¬）です。外延性で集合の等号を元ごとの所属条件の同値に直し、これらの論理式を証明しました。

#### 補集合の基準

型 α 全体に対する補集合と、任意の集合 U から A を除く相対補集合を区別しましょう。U が `Set.univ` なら二つは一致します。

#### 排中律を使う箇所

第12・15・16・19問は、与えられた連言・選言を組み立てたり分けたりするだけで、排中律を必要としません。第13問の順方向は `by_cases`、第18問の順方向は `by_contra` で排中律を使います。第14・20問でも第2・7回の古典論理に依存する定理を再利用しました。

次に学べるのは第8回「集合族と添字」です。

</details>
