# 第9ワールド：冪集合と直積

対応：第22回講座・Math215 第II巻 第9章（本文160〜164ページ）。

Set α、Set (Set α)、Set (α × β) を区別し、有限集合は Finset を用いて数えます。

## 学習順序と模範解答

### 1. 冪集合の定義（★☆☆）

A の冪集合の元は A の部分集合です。A : Set α ならば冪集合の型は Set (Set α) です。

```lean

example {α : Type*} (A B : Set α) : B ∈ Set.powerset A ↔ B ⊆ A := by
  rfl

```

集合への所属が、集合どうしの包含に変わりました。



### 2. 空集合は冪集合の元（★☆☆）

空集合はどんな集合の部分集合でもあります。冪集合の定義からこの事実を使います。

```lean

example {α : Type*} (A : Set α) : (∅ : Set α) ∈ Set.powerset A := by
  change (∅ : Set α) ⊆ A
  exact Set.empty_subset A

```

空集合は A が空であっても冪集合の元です。



### 3. 集合自身は冪集合の元（★☆☆）

A 自身も A の部分集合です。包含の定義に戻って証明します。

```lean

example {α : Type*} (A : Set α) : A ∈ Set.powerset A := by
  change A ⊆ A
  intro x hx
  exact hx

```

空集合と A 自身は常に冪集合の元ですが、A が空なら同じ元です。



### 4. 一点集合が冪集合に属する条件（★★☆）

a 一つからなる集合が A の部分集合であることと、a が A に属することは同値です。

```lean

example {α : Type*} (A : Set α) (a : α) : ({a} : Set α) ∈ Set.powerset A ↔ a ∈ A := by
  change ({a} : Set α) ⊆ A ↔ a ∈ A
  constructor
  intro h
  apply h
  exact Set.mem_singleton_iff.mpr rfl
  intro ha
  intro x hx
  have heq : x = a := Set.mem_singleton_iff.mp hx
  subst x
  exact ha

```

冪集合の元と元の集合の元を混同しないことが大切です。



### 5. 空集合の冪集合は一点集合（★★★）

空集合の冪集合には空集合そのものが一つだけ含まれます。集合の集合なので外延性は一段だけ使います。

```lean

example {α : Type*} : Set.powerset (∅ : Set α) = ({∅} : Set (Set α)) := by
  apply Set.ext
  intro B
  change B ⊆ (∅ : Set α) ↔ B = ∅
  constructor
  intro hB
  exact Set.Subset.antisymm hB (Set.empty_subset B)
  intro hB
  subst B
  exact Set.empty_subset (∅ : Set α)

```

空集合は元を持ちませんが、その冪集合は元を一つ持ちます。



### 6. 冪集合の包含（★★☆）

A ⊆ B なら A の部分集合は B の部分集合でもあります。集合を取る intro と元を取る intro を区別しましょう。

```lean

example {α : Type*} (A B : Set α) (hAB : A ⊆ B) : Set.powerset A ⊆ Set.powerset B := by
  intro S hS
  change S ⊆ A at hS
  change S ⊆ B
  intro x hx
  have hxA : x ∈ A := hS hx
  exact hAB hxA

```

二段階の包含と、二種類の型を確認しました。



### 7. 有限集合の要素数（★☆☆）

Finset α は有限集合です。Set α とは別の型で、card は要素数を自然数で返します。同じ元を二度列挙しても一度だけ数えます。

```lean

example : ({1, 1, 2, 3} : Finset ℕ).card = 3 := by
  decide

```

Set は一般の集合、Finset は有限集合を扱うための型です。



### 8. 二つの元を持つ集合の冪集合（★☆☆）

TextII.two は自然数 1 と 2 からなる Finset です。空集合、二つの一点集合、集合自身の四つが部分集合です。

```lean

example : TextII.two.powerset = ({∅, {1}, {2}, {1, 2}} : Finset (Finset ℕ)) := by
  decide

```

冪集合の型は Finset (Finset ℕ) です。



### 9. 二つの元から作る部分集合の個数（★☆☆）

1 と 2 のそれぞれを入れるか入れないかで四通りになります。

```lean

example : TextII.two.powerset.card = 4 := by
  decide

```

2 個の元から得られる部分集合は 2^2 = 4 個です。



### 10. 命題9.3：冪集合の要素数（★☆☆）

有限集合の各元について入れるか入れないかを選ぶと、一つの部分集合が決まります。n 個なら 2^n 通りです。Mathlib の定理を利用し、帰納法による一般証明はここでは扱いません。

```lean

example {α : Type*} (A : Finset α) : A.powerset.card = 2 ^ A.card := by
  exact Finset.card_powerset A

```

空の有限集合にも公式は適用でき、部分集合は一つです。



### 11. 順序対の二つの成分（★☆☆）

順序対は位置を区別します。第一成分と第二成分は異なる型でも構いません。今回は自然数と Bool の組です。

```lean

example : ((3, true) : ℕ × Bool).1 = 3 ∧ ((3, true) : ℕ × Bool).2 = true := by
  constructor
  rfl
  rfl

```

p.1 と p.2 は順序対の成分を取り出します。



### 12. 順序対の等号と成分の等号（★★☆）

順序対が等しいことは、対応する二成分がそれぞれ等しいことと同値です。congrArg f h は等号 h の両辺に関数 f を適用します。

```lean

example {α β : Type*} (a c : α) (b d : β) : ((a, b) : α × β) = (c, d) ↔ a = c ∧ b = d := by
  constructor
  intro h
  constructor
  exact congrArg (fun p : α × β => p.1) h
  exact congrArg (fun p : α × β => p.2) h
  intro h
  rcases h with ⟨hac, hbd⟩
  subst c
  subst d
  rfl

```

集合の等号とは異なり、順序対の等号は成分を比較します。



### 13. 順序対は順番を区別する（★★☆）

(1, 2) と (2, 1) が等しいと仮定すると、第一成分が等しくなり矛盾します。

```lean

example : ((1, 2) : ℕ × ℕ) ≠ (2, 1) := by
  intro h
  have hbad : (1 : ℕ) = 2 := congrArg (fun p : ℕ × ℕ => p.1) h
  norm_num at hbad

```

一般の順序対は、成分を入れ替えると異なる対象になります。



### 14. 補足：Kuratowski の構成と第一成分（★★☆）

TextII.kuratowski a b は a の一点集合と a,b の集合を元とする集合です。通常の Prod とは別の構成です。ここでは完全な特徴付けではなく、第一成分 a が外側の集合のどの元にも属することを示します。

```lean

example {α : Type*} (a b : α) (S : Set α) (hS : S ∈ TextII.kuratowski a b) : a ∈ S := by
  change S = ({a} : Set α) ∨ S = ({a, b} : Set α) at hS
  rcases hS with h1 | h2
  subst S
  exact Set.mem_singleton_iff.mpr rfl
  subst S
  change a = a ∨ a = b
  left
  rfl

```

a = b でも成立します。この問題は Kuratowski の完全な順序対の等号定理ではありません。



### 15. 直積の定義（★☆☆）

A : Set α と B : Set β の直積は Set (α × β) 型です。順序対の型 α × β そのものとは異なります。

```lean

example {α β : Type*} (A : Set α) (B : Set β) (a : α) (b : β) : (a, b) ∈ Set.prod A B ↔ a ∈ A ∧ b ∈ B := by
  rfl

```

直積への所属が命題論理の連言に対応します。



### 16. 直積への所属を証明する（★☆☆）

第一成分が A に属し、第二成分が B に属するとき、順序対は直積の元です。

```lean

example {α β : Type*} (A : Set α) (B : Set β) (a : α) (b : β) (ha : a ∈ A) (hb : b ∈ B) : (a, b) ∈ Set.prod A B := by
  change a ∈ A ∧ b ∈ B
  constructor
  exact ha
  exact hb

```

直積への所属は二つの条件を同時に満たすことです。



### 17. 直積から第一成分の所属を取り出す（★☆☆）

p は順序対、hp は直積への所属の証明です。二種類の .1 の意味を意識します。

```lean

example {α β : Type*} (A : Set α) (B : Set β) (p : α × β) (hp : p ∈ Set.prod A B) : p.1 ∈ A := by
  change p.1 ∈ A ∧ p.2 ∈ B at hp
  exact hp.1

```

p.1 は対象、hp.1 は命題の証明です。



### 18. 直積と存在量化（★★★）

直積の元 z は A の元 a と B の元 b から作られた順序対である、と表現できます。

```lean

example {α β : Type*} (A : Set α) (B : Set β) (z : α × β) : z ∈ Set.prod A B ↔ ∃ a ∈ A, ∃ b ∈ B, z = (a, b) := by
  constructor
  intro hz
  rcases z with ⟨a, b⟩
  change a ∈ A ∧ b ∈ B at hz
  exact ⟨a, hz.1, b, hz.2, rfl⟩
  intro h
  rcases h with ⟨a, ha, b, hb, heq⟩
  subst z
  exact ⟨ha, hb⟩

```

順序対そのものにも rcases を使うことができます。



### 19. 直積は一般に交換できない（★★★）

1 だけの集合と 2 だけの集合を使います。(1,2) は一方の直積に属しますが、逆順の直積には属しません。両方の元の型は ℕ なので等号で比較できます。
補助命題は `have hp : ((1, 2) : ℕ × ℕ) ∈ Set.prod ({1} : Set ℕ) ({2} : Set ℕ) := ⟨Set.mem_singleton_iff.mpr rfl, Set.mem_singleton_iff.mpr rfl⟩` と書けます。

```lean

example : Set.prod ({1} : Set ℕ) ({2} : Set ℕ) ≠ Set.prod ({2} : Set ℕ) ({1} : Set ℕ) := by
  intro h
  have hp : ((1, 2) : ℕ × ℕ) ∈ Set.prod ({1} : Set ℕ) ({2} : Set ℕ) := ⟨Set.mem_singleton_iff.mpr rfl, Set.mem_singleton_iff.mpr rfl⟩
  rw [h] at hp
  change (1 : ℕ) ∈ ({2} : Set ℕ) ∧ (2 : ℕ) ∈ ({1} : Set ℕ) at hp
  have hbad : (1 : ℕ) = 2 := Set.mem_singleton_iff.mp hp.1
  norm_num at hbad

```

直積は一般には交換法則を満たしません。異なる型ではそもそも直接比較できない場合もあります。



### 20. 有限集合の直積の要素数（★☆☆）

A の元 m 通りのそれぞれに対して B の元 n 通りを選ぶので、直積は m*n 個です。Finset.product と Finset.card を使います。

```lean

example {α β : Type*} (A : Finset α) (B : Finset β) : (A.product B).card = A.card * B.card := by
  exact Finset.card_product A B

```

冪集合は部分集合を数え、直積は順序対を数えます。



### 21. 演習9.6：三つの元の冪集合を列挙する（★★☆）

TextII.Letter は a,b,c の三つの異なる元からなる型です。TextII.letters はそれらを集めた有限集合です。空集合、一元集合三つ、二元集合三つ、三元集合一つを列挙します。

```lean

example : TextII.letters.powerset = ({∅, {TextII.Letter.a}, {TextII.Letter.b}, {TextII.Letter.c}, {TextII.Letter.a, TextII.Letter.b}, {TextII.Letter.a, TextII.Letter.c}, {TextII.Letter.b, TextII.Letter.c}, {TextII.Letter.a, TextII.Letter.b, TextII.Letter.c}} : Finset (Finset TextII.Letter)) := by
  decide

```

異なる三つの元からは 8 個の部分集合が作られます。



### 22. 演習9.6：三つの元の冪集合の要素数（★☆☆）

部分集合を要素数ごとに分類すると 1+3+3+1=8 個です。

```lean

example : TextII.letters.powerset.card = 8 := by
  decide

```

2^3 = 8 とも一致します。



### 23. 発展：相異なる三元の冪集合の要素数（★★☆）

具体的な Letter から任意の型 α へ一般化します。等号が決定可能で、a,b,c が相異なるという仮定を使います。今回は三元集合の要素数に関する Mathlib の定理を利用します。

```lean

example {α : Type*} [DecidableEq α] (a b c : α) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) : ({a, b, c} : Finset α).powerset.card = 8 := by
  have hcard : ({a, b, c} : Finset α).card = 3 := Finset.card_triple_eq_three_iff.mpr ⟨hab, hac, hbc⟩
  norm_num [TextII.powersetCard, hcard]

```

相異なるという仮定が重要です。三つの元が全て同じなら部分集合は二つになります。



### 24. 演習9.7(1)：A × B の列挙（★☆☆）

TextII.exerciseA は 1,2,3、TextII.exerciseB は 4,5 からなる有限集合です。各第一成分に対して二つの第二成分があります。

```lean

example : TextII.exerciseA.product TextII.exerciseB = ({(1, 4), (1, 5), (2, 4), (2, 5), (3, 4), (3, 5)} : Finset (ℕ × ℕ)) := by
  decide

```

直積は六つの順序対からなる集合です。



### 25. 演習9.7(1)：B × A の列挙（★☆☆）

先ほどとは第一成分と第二成分の役割が逆です。第一成分は 4 または 5、第二成分は 1,2,3 です。

```lean

example : TextII.exerciseB.product TextII.exerciseA = ({(4, 1), (4, 2), (4, 3), (5, 1), (5, 2), (5, 3)} : Finset (ℕ × ℕ)) := by
  decide

```

A × B と B × A はこの例では異なりますが、要素数は等しいです。



### 26. 演習9.7(1)：直積の要素数（★☆☆）

元の集合の要素数は 3 と 2 です。直積の要素数の公式を再利用します。

```lean

example : (TextII.exerciseA.product TextII.exerciseB).card = 6 := by
  refine (Finset.card_product TextII.exerciseA TextII.exerciseB).trans ?_
  decide

```

3 × 2 = 6 です。別解として decide でも計算できます。



### 27. 演習9.7(2)：B の冪集合を列挙する（★☆☆）

B の元は 4 と 5 です。今度は順序対ではなく、B の全ての部分集合を数えます。

```lean

example : TextII.exerciseB.powerset = ({∅, {4}, {5}, {4, 5}} : Finset (Finset ℕ)) := by
  decide

```

元は順序対ではなく有限集合です。



### 28. 演習9.7(2)：B の冪集合の要素数（★☆☆）

二つの元を持つ B の冪集合には 2^2 = 4 個の部分集合が含まれます。

```lean

example : TextII.exerciseB.powerset.card = 4 := by
  decide

```

直積の六個と冪集合の四個は異なる対象を数えています。



### 29. 演習9.7(3)：空集合との直積（★★☆）

任意の集合 A と空集合との直積は空集合です。第二成分を選べないためです。外延性を一段だけ適用し、連言と False の問題に変換します。

```lean

example {α β : Type*} (A : Set α) : Set.prod A (∅ : Set β) = (∅ : Set (α × β)) := by
  apply Set.ext
  intro p
  change (p.1 ∈ A ∧ False) ↔ False
  constructor
  intro h
  exact h.2
  intro hf
  exact False.elim hf

```

空集合の冪集合は一点集合ですが、空集合との直積は空集合です。集合の元の型と所属条件を意識しましょう。



## 補足

`congrArg` はタクティクではなく、等号に関数を適用する定理です。Kuratowski の完全な等号の特徴付けは講座と同様に範囲外です。

第23問は講座の card_insert_of_notMem による計算を、Mathlib v4.36.0 の card_triple_eq_three_iff で置き換えました。三つの非等号を明示的に使います。

`decide` を使う具体例は、実際に全ての候補を紙で列挙してから実行しましょう。一般の Set の等号を decide で証明できるという意味ではありません。

## 通常の Lean での補足（ゲーム外）

以下は VS Code などの通常の Lean ファイルで実行します。`#eval` はタクティクではないため Typewriter の証明欄には入力しません。

```lean
import Game.Topics.PowersetsProducts

#eval ({1, 2, 3} : Finset ℕ).card
#eval ({1, 1, 2, 3} : Finset ℕ).card
#eval ((1, 2) : ℕ × ℕ).1
#eval ((1, 2) : ℕ × ℕ).2
#eval TextII.letters.powerset.card
#eval (TextII.exerciseA.product TextII.exerciseB).card
```

期待する値は順に 3, 3, 1, 2, 8, 6 です。
