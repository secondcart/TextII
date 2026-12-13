# 第7ワールド：集合演算

Math215 第II巻第7章（第20回、本文152〜155ページ）に対応。講座本文に基づく。

集合演算を論理演算に翻訳する。Lean の補集合は型全体に相対的であり、任意の U に関する補集合は `U \ A` と書く。

## 問題と模範解答

### 1. 和集合の定義

和集合は少なくとも一方に属する元の集合です。両方に属する場合も含みます。Leanでは所属条件と右辺の選言は定義上同じです。

```lean
example {α : Type*} (A B : Set α) (x : α) : x ∈ A ∪ B ↔ x ∈ A ∨ x ∈ B := by
  rfl
```

和集合は選言に対応します。rfl は等号だけでなく、定義上同じ命題の同値にも使えます。

### 2. 共通部分の定義

共通部分は両方に属する元の集合です。前問と比較しましょう。

```lean
example {α : Type*} (A B : Set α) (x : α) : x ∈ A ∩ B ↔ x ∈ A ∧ x ∈ B := by
  rfl
```

共通部分は連言に対応します。

### 3. 和集合への所属

A に属することから和集合への所属を示します。B に属さないことを示す必要はありません。

```lean
example {α : Type*} (A B : Set α) (x : α) (hx : x ∈ A) : x ∈ A ∪ B := by
  change x ∈ A ∨ x ∈ B
  left
  exact hx
```

和集合への所属は、選言の一方を示せば十分です。

### 4. 共通部分への所属

共通部分への所属には両方の所属条件が必要です。

```lean
example {α : Type*} (A B : Set α) (x : α) (ha : x ∈ A) (hb : x ∈ B) : x ∈ A ∩ B := by
  change x ∈ A ∧ x ∈ B
  constructor
  exact ha
  exact hb
```

連言の証明と同じです。別解は `exact ⟨ha, hb⟩` です。

### 5. 共通部分の所属を分解する

今度は共通部分への所属が仮定にあります。連言の分解を思い出しましょう。

```lean
example {α : Type*} (A B : Set α) (x : α) (hx : x ∈ A ∩ B) : x ∈ A := by
  change x ∈ A ∧ x ∈ B at hx
  rcases hx with ⟨ha, hb⟩
  exact ha
```

ゴールにある連言は組み立て、仮定にある連言は分解します。

### 6. 共通部分は元の集合の部分集合

包含の定義は、左の任意の元が右にも属することです。

```lean
example {α : Type*} (A B : Set α) : A ∩ B ⊆ A := by
  intro x hx
  rcases hx with ⟨ha, hb⟩
  exact ha
```

共通部分の元は必ず A の元でもあります。

### 7. 元の集合は和集合の部分集合

前問と対になる包含です。和集合には A の元がすべて含まれます。

```lean
example {α : Type*} (A B : Set α) : A ⊆ A ∪ B := by
  intro x hx
  left
  exact hx
```

和集合は元の集合より小さくなりません。等しくなる場合もあります。

### 8. 差集合の定義

差集合は A に属し B に属さない元の集合です。引き算とは異なり、所属と非所属を組み合わせます。

```lean
example {α : Type*} (A B : Set α) (x : α) : x ∈ A \ B ↔ x ∈ A ∧ x ∉ B := by
  rfl
```

差集合は連言と否定に対応します。

### 9. 差集合は元の集合の部分集合

B に属さない条件を取り出しても、今回の目標には使う必要がありません。

```lean
example {α : Type*} (A B : Set α) : A \ B ⊆ A := by
  intro x hx
  rcases hx with ⟨ha, hnb⟩
  exact ha
```

差集合の任意の元は A に属します。

### 10. 型全体に対する補集合

Lean の Aᶜ は型 α 全体に対する補集合です。任意の全体集合 U に対する教科書の補集合は U ∖ A（Lean のバックスラッシュ記号）で表します。

```lean
example {α : Type*} (A : Set α) (x : α) : x ∈ Aᶜ ↔ x ∉ A := by
  rfl
```

全体集合を意識してください。型全体に対する補集合と、任意の U に関する相対補集合は一般に異なります。

### 11. 全体型と相対補集合

Set.univ は型 α のすべての元からなる集合で、所属条件は True です。集合の外延性から証明します。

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

相対補集合で全体集合を Set.univ に取ったものが Lean の補集合です。

### 12. 相対補集合のDe Morgan：和集合の否定

定理7.2の第一式。任意の全体集合 U に対して証明します。x ∈ U を両辺に保持し、選言の否定を扱います。A,B が U の部分集合であるという追加仮定は不要です。

```lean
example {α : Type*} (U A B : Set α) : U \ (A ∪ B) = (U \ A) ∩ (U \ B) := by
  ext x
  change (x ∈ U ∧ ¬ (x ∈ A ∨ x ∈ B)) ↔ ((x ∈ U ∧ x ∉ A) ∧ (x ∈ U ∧ x ∉ B))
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
  exact hna ha
  exact hnb hb
```

両方向とも排中律による場合分けは不要です。U への所属は二つの目標で再利用できます。

### 13. 相対補集合のDe Morgan：共通部分の否定

定理7.2の第二式。順方向は一般の所属命題の真偽で場合分けするため古典論理を使います。

```lean
example {α : Type*} (U A B : Set α) : U \ (A ∩ B) = (U \ A) ∪ (U \ B) := by
  classical
  ext x
  change (x ∈ U ∧ ¬ (x ∈ A ∧ x ∈ B)) ↔ ((x ∈ U ∧ x ∉ A) ∨ (x ∈ U ∧ x ∉ B))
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

逆方向は与えられた選言を分解するだけなので、古典論理は不要です。順方向との違いを確認しましょう。

### 14. 論理版De Morganを補集合に応用する

前二問は任意の U に関する補集合でした。ここでは型全体に対する二つの法則を、すでに第2ワールドで証明した論理版の定理で示します。

```lean
example {α : Type*} (A B : Set α) : (A ∪ B)ᶜ = Aᶜ ∩ Bᶜ ∧ (A ∩ B)ᶜ = Aᶜ ∪ Bᶜ := by
  constructor
  ext x
  change (¬ (x ∈ A ∨ x ∈ B)) ↔ (x ∉ A ∧ x ∉ B)
  exact TextII.deMorganOr (x ∈ A) (x ∈ B)
  ext x
  change (¬ (x ∈ A ∧ x ∈ B)) ↔ (x ∉ A ∨ x ∉ B)
  exact TextII.deMorganAnd (x ∈ A) (x ∈ B)
```

集合版の法則は、外延性と論理版の法則から導けます。第二式は利用した定理を通じて古典論理に依存します。

### 15. 分配法則：共通部分が外側

命題7.3の第一式。連言が選言に分配されることを集合に適用します。

```lean
example {α : Type*} (A B C : Set α) : A ∩ (B ∪ C) = (A ∩ B) ∪ (A ∩ C) := by
  ext x
  change (x ∈ A ∧ (x ∈ B ∨ x ∈ C)) ↔ ((x ∈ A ∧ x ∈ B) ∨ (x ∈ A ∧ x ∈ C))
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

第2ワールドの命題論理の分配法則と同じ構造です。

### 16. 分配法則：和集合が外側

命題7.3の第二式。講座の構成的な別証明を採用します。与えられた選言を分解すれば、一般の排中律を利用する必要はありません。

```lean
example {α : Type*} (A B C : Set α) : A ∪ (B ∩ C) = (A ∪ B) ∩ (A ∪ C) := by
  ext x
  change (x ∈ A ∨ (x ∈ B ∧ x ∈ C)) ↔ ((x ∈ A ∨ x ∈ B) ∧ (x ∈ A ∨ x ∈ C))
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

二種類の分配法則が成立します。今回の証明では by_cases ではなく、すでに与えられた選言を rcases で分解しました。

### 17. 対称差：どちらか一方だけに属する

対称差は (A ∖ B) ∪ (B ∖ A) です。TextII.symDiffLocal はこの定義をそのまま表す講義用の集合です。両方に属する元は対称差には含まれません。

```lean
example {α : Type*} (A B : Set α) (x : α) : x ∈ TextII.symDiffLocal A B ↔ (x ∈ A ∧ x ∉ B) ∨ (x ∈ B ∧ x ∉ A) := by
  rfl
```

対称差は排他的な「または」に対応します。通常の和集合とは異なります。

### 18. 対称差が空集合であるための必要十分条件

対称差が空なら、A だけに属する元も B だけに属する元もありません。順方向では背理法で所属を示し、逆方向では等しい集合の差が空であることを示します。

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
  change False at hx
  exact hx
  intro hb
  by_contra hna
  have hx : x ∈ TextII.symDiffLocal A B := Or.inr ⟨hb, hna⟩
  rw [h] at hx
  change False at hx
  exact hx
  intro h
  subst B
  ext x
  change ((x ∈ A ∧ x ∉ A) ∨ (x ∈ A ∧ x ∉ A)) ↔ False
  constructor
  intro hx
  rcases hx with ⟨ha, hna⟩ | ⟨ha, hna⟩
  exact hna ha
  exact hna ha
  intro hf
  exact False.elim hf
```

対称差は二つの集合のずれを表します。rw は等号を根拠に書き換え、change は定義上同じ式に変えます。

### 19. 演習7.4：和集合を引く差集合

章末演習です。まず紙で所属条件を展開しましょう。第12問と同じ構造ですが、今回は論理版De Morganの法則を明示的に使い、教科書の同値変形を一段ずつ追います。

```lean
example {α : Type*} (A B C : Set α) : A \ (B ∪ C) = (A \ B) ∩ (A \ C) := by
  ext x
  change (x ∈ A ∧ ¬ (x ∈ B ∨ x ∈ C)) ↔ ((x ∈ A ∧ x ∉ B) ∧ (x ∈ A ∧ x ∉ C))
  rw [TextII.deMorganOr (x ∈ B) (x ∈ C)]
  constructor
  intro h
  rcases h with ⟨ha, hnb, hnc⟩
  exact ⟨⟨ha, hnb⟩, ⟨ha, hnc⟩⟩
  intro h
  rcases h with ⟨⟨ha, hnb⟩, ⟨_, hnc⟩⟩
  exact ⟨ha, hnb, hnc⟩
```

教科書の同値変形に対応する証明です。同じ証明を複数回使えます。第12問の定理を使う短い別解もあります。

### 20. 演習7.4の別解：一般の定理を再利用する

前問と同じ命題を、今度は第12問の一般定理から導きます。相対補集合の全体集合 U に何を代入すればよいか考えてください。

```lean
example {α : Type*} (A B C : Set α) : A \ (B ∪ C) = (A \ B) ∩ (A \ C) := by
  exact TextII.relativeDeMorganUnion A B C
```

同じ構造を見抜けば、すでに証明した定理を再利用できます。短い証明そのものより、再利用できる理由を理解することが大切です。

## 別解：calc と古典論理による第二分配法則

Typewriter では入れ子の証明に制約があるため、通常の Lean で実行する `Test/World07Calc.lean` に収録。

```lean
import Game.Topics.SetOperations

/-! ゲーム外の補助教材。演習7.4の教科書の同値変形を calc で再現する。 -/
example {α : Type*} (A B C : Set α) : A \ (B ∪ C) = (A \ B) ∩ (A \ C) := by
  ext x
  calc
    x ∈ A \ (B ∪ C) ↔ x ∈ A ∧ ¬ (x ∈ B ∨ x ∈ C) := by rfl
    _ ↔ x ∈ A ∧ (x ∉ B ∧ x ∉ C) := by
      rw [TextII.deMorganOr (x ∈ B) (x ∈ C)]
    _ ↔ (x ∈ A ∧ x ∉ B) ∧ (x ∈ A ∧ x ∉ C) := by
      constructor
      · intro h
        rcases h with ⟨ha, hnb, hnc⟩
        exact ⟨⟨ha, hnb⟩, ⟨ha, hnc⟩⟩
      · intro h
        rcases h with ⟨⟨ha, hnb⟩, ⟨_, hnc⟩⟩
        exact ⟨ha, hnb, hnc⟩
    _ ↔ x ∈ (A \ B) ∩ (A \ C) := by rfl

-- 講座に沿った古典論理による第二分配法則の別解。
example {α : Type*} (A B C : Set α) : A ∪ (B ∩ C) = (A ∪ B) ∩ (A ∪ C) := by
  classical
  ext x
  change (x ∈ A ∨ (x ∈ B ∧ x ∈ C)) ↔ ((x ∈ A ∨ x ∈ B) ∧ (x ∈ A ∨ x ∈ C))
  constructor
  · intro h
    rcases h with ha | ⟨hb, hc⟩
    · exact ⟨Or.inl ha, Or.inl ha⟩
    · exact ⟨Or.inr hb, Or.inr hc⟩
  · intro h
    rcases h with ⟨hab, hac⟩
    by_cases ha : x ∈ A
    · exact Or.inl ha
    · right
      constructor
      · rcases hab with ha' | hb
        · exact False.elim (ha ha')
        · exact hb
      · rcases hac with ha' | hc
        · exact False.elim (ha ha')
        · exact hc

```

## 確認問題（紙で考える）

1. 和集合と共通部分の所属条件は何か。
2. 差集合の所属条件は何か。
3. 任意の U に関する補集合はどう書くか。
4. 和集合の補集合は何と等しいか。
5. 二つの De Morgan の法則のうちどちらの順方向が一般に古典論理を必要とするか。
6. 和集合が外側の分配法則を書け。
7. 対称差が空となる必要十分条件は何か。
8. ext と change は何のために使うか。

解答：1. 選言と連言。2. A に属し B に属さない。3. `U \ A`。4. 補集合の共通部分。5. 共通部分の否定から非所属の選言を導く方向。6. `A ∪ (B ∩ C) = (A ∪ B) ∩ (A ∪ C)`。7. A = B。8. 所属条件の同値に変換し、定義を展開する。

## 次回

集合族と添字。任意個の和集合・共通部分と量化記号を結び付ける。
