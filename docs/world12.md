# 第12ワールド：順序関係

第25回・第II巻第12章（本文174〜178ページ）をもとに作成。
台集合は型全体。任意の部分集合だけに制限する場合は所属条件または部分型を用いる。
前回の修正に合わせ、反射性・反対称性・推移性には TextII.RelRefl、TextII.RelAntisymm、TextII.RelTrans を使用する。
半順序と比較可能性は別の条件である。最大元・極大元・上限を区別する。

## 学習順序

| 問 | 内容 | 難易度 |
|---:|---|---|
| 1 | 包含関係は半順序 | ★★★ |
| 2 | 正の自然数の整除：反射性 | ★☆☆ |
| 3 | 正の自然数の整除：反対称性 | ★★☆ |
| 4 | 正の自然数の整除：推移性 | ★★☆ |
| 5 | 正の自然数の整除は半順序 | ★☆☆ |
| 6 | 実数の比較可能性 | ★☆☆ |
| 7 | 最大元の一意性 | ★★☆ |
| 8 | 最小元の一意性 | ★★☆ |
| 9 | 最大元なら極大元 | ★★☆ |
| 10 | 最小元なら極小元 | ★★☆ |
| 11 | 全順序では極大元が最大元になる | ★★★ |
| 12 | 一点を除いた集合は真部分集合 | ★★☆ |
| 13 | 一点を除いた真部分集合は極大 | ★★★ |
| 14 | 例12.3：1,2 からなる極大元 | ★☆☆ |
| 15 | 例12.3：1,3 からなる極大元 | ★☆☆ |
| 16 | 例12.3：2,3 からなる極大元 | ★☆☆ |
| 17 | 台集合を制限すると上界が存在しない | ★★★ |
| 18 | 例12.3：真部分集合全体に最大元はない | ★★★ |
| 19 | 上限の一意性 | ★★☆ |
| 20 | 下限の一意性 | ★★☆ |
| 21 | 最大元なら上限 | ★★☆ |
| 22 | 集合に属する上限なら最大元 | ★☆☆ |
| 23 | 最小元なら下限 | ★★☆ |
| 24 | 集合に属する下限なら最小元 | ★☆☆ |
| 25 | 一点集合二つの上界の条件 | ★★★ |
| 26 | 一点集合二つの上限 | ★★★ |
| 27 | 確認問題：下界は空集合だけ | ★★★ |
| 28 | 確認問題：下限は空集合 | ★★☆ |
| 29 | 開区間：上界候補より大きい点を作る | ★★★ |
| 30 | 開区間 (0,1) の上限は1 | ★★★ |
| 31 | 開区間の反転 | ★★☆ |
| 32 | 開区間 (0,1) の下限は0 | ★★★ |
| 33 | 演習12.4-A：冪集合の最大元 | ★★☆ |
| 34 | 演習12.4-B：冪集合の最小元 | ★☆☆ |
| 35 | 一点集合の包含の補助定理 | ★☆☆ |
| 36 | 演習12.4-C：冪集合は全順序でない | ★★★ |
| 37 | 最小公倍数12の整除条件 | ★★☆ |
| 38 | 演習12.5-A：上界は12の正の倍数 | ★★★ |
| 39 | 演習12.5-B：整除順序での上限は12 | ★★☆ |
| 40 | 演習12.5-C準備：12は集合に属さない | ★★☆ |
| 41 | 演習12.5-C：最大元は存在しない | ★★★ |

## 補足
- `properSets X` を台集合とする場合、上界候補もそこに属する必要がある。第17問付近の非存在の証明はこの条件を明示している。
- `X3` の例で、一点を除いた三つの集合は極大元。一般定理は異なる二元を持つ X で最大元が存在しないことも示す。
- 一点集合二つの上限は二元集合、下限は空集合。教科書の冪集合に制限してもこれらは台集合に属する。
- 開区間 (0,1) では上限1・下限0。端点は区間に属さない。
- 正の自然数の整除順序における B46 の上界は12の正の倍数。通常の大小関係と混同しない。
- `PartialOrder α`、`LinearOrder α` は標準の順序型クラス。補助教材で確認する。
- `IsGreatest`、`IsLeast`、`IsLUB`、`IsGLB` は標準の表現。今回のゲームでは定義を理解するため独自述語を採用する。

## 参照した公開ソース（Lean 4.36.0）
- https://github.com/leanprover/lean4/blob/v4.36.0/src/Init/Data/Nat/Dvd.lean
- https://github.com/leanprover/lean4/blob/v4.36.0/src/Init/Data/Nat/Lcm.lean
- https://github.com/leanprover-community/mathlib4/blob/v4.36.0/Mathlib/Order/Defs/LinearOrder.lean

## 模範解答

### 1. 包含関係は半順序
半順序は反射性・反対称性・推移性です。第10回の独自述語を再利用します。任意の集合の冪集合にも包含関係を制限できます。
```lean
example {α : Type*} : TextII.IsPartialRel (fun S T : Set α => S ⊆ T) := by
  unfold TextII.IsPartialRel
  constructor
  intro S x hx
  exact hx
  constructor
  intro S T hST hTS
  exact Set.Subset.antisymm hST hTS
  intro S T V hST hTV x hx
  have hxT : x ∈ T := hST hx
  exact hTV hxT
```
集合の包含は半順序です。

### 2. 正の自然数の整除：反射性
教科書の自然数は正の自然数です。第4回で定義した PosNat を使用します。
```lean
example : TextII.RelRefl TextII.dvdOrder := by
  intro a
  change a.val ∣ a.val
  refine ⟨1, ?_⟩
  ring
```
0 を除いた部分型であることを意識しましょう。

### 3. 正の自然数の整除：反対称性
整数上の整除は反対称的ではありませんでしたが、正の自然数では反対称性が成立します。
```lean
example : TextII.RelAntisymm TextII.dvdOrder := by
  intro a b hab hba
  change a.val ∣ b.val at hab
  change b.val ∣ a.val at hba
  have h1 : a.val ≤ b.val := Nat.le_of_dvd b.property hab
  have h2 : b.val ≤ a.val := Nat.le_of_dvd a.property hba
  apply Subtype.ext
  exact le_antisymm h1 h2
```
正である証明 a.property と b.property が必要です。

### 4. 正の自然数の整除：推移性
第10回の整除の推移性と同じ構造です。
```lean
example : TextII.RelTrans TextII.dvdOrder := by
  intro a b c hab hbc
  change a.val ∣ b.val at hab
  change b.val ∣ c.val at hbc
  change a.val ∣ c.val
  rcases hab with ⟨k, hk⟩
  rcases hbc with ⟨l, hl⟩
  refine ⟨k * l, ?_⟩
  rw [hl, hk]
  ring
```
証人の積を構成すればよいことを再確認しました。

### 5. 正の自然数の整除は半順序
三つの性質を組み合わせます。
```lean
example : TextII.IsPartialRel TextII.dvdOrder := by
  constructor
  exact TextII.dvdOrderRefl
  constructor
  exact TextII.dvdOrderAnti
  exact TextII.dvdOrderTrans
```
整除関係を半順序として利用できるようになりました。

### 6. 実数の比較可能性
全順序は半順序に比較可能性を加えたものです。IsTotalRel は比較可能性だけを表します。
```lean
example : TextII.IsTotalRel (fun a b : ℝ => a ≤ b) := by
  intro a b
  exact le_total a b
```
後でこの選言を場合分けします。

### 7. 最大元の一意性
最大元は集合に属する必要があります。二つ存在したとして反対称性を使います。
```lean
example {α : Type*} {R : α → α → Prop} {B : Set α} {m n : α} (hR : TextII.IsPartialRel R) (hm : TextII.GreatestIn R B m) (hn : TextII.GreatestIn R B n) : m = n := by
  have hmn : R m n := hn.2 m hm.1
  have hnm : R n m := hm.2 n hn.1
  exact hR.2.1 m n hmn hnm
```
存在は保証しませんが、存在すれば一意です。

### 8. 最小元の一意性
最大元の証明の向きを反対にします。
```lean
example {α : Type*} {R : α → α → Prop} {B : Set α} {m n : α} (hR : TextII.IsPartialRel R) (hm : TextII.LeastIn R B m) (hn : TextII.LeastIn R B n) : m = n := by
  have hmn : R m n := hm.2 n hn.1
  have hnm : R n m := hn.2 m hm.1
  exact hR.2.1 m n hmn hnm
```
最小元も存在すれば一意です。

### 9. 最大元なら極大元
極大元は自分より真に大きい元がない元です。最大元の条件より弱い条件です。
```lean
example {α : Type*} {R : α → α → Prop} {B : Set α} {m : α} (hR : TextII.IsPartialRel R) (hm : TextII.GreatestIn R B m) : TextII.MaximalIn R B m := by
  refine ⟨hm.1, ?_⟩
  intro h
  rcases h with ⟨b, hb, hmb, hne⟩
  have hbm : R b m := hm.2 b hb
  exact hne (hR.2.1 m b hmb hbm)
```
最大元なら必ず極大元です。

### 10. 最小元なら極小元
最大元と極大元の関係の双対です。
```lean
example {α : Type*} {R : α → α → Prop} {B : Set α} {m : α} (hR : TextII.IsPartialRel R) (hm : TextII.LeastIn R B m) : TextII.MinimalIn R B m := by
  refine ⟨hm.1, ?_⟩
  intro h
  rcases h with ⟨b, hb, hbm, hne⟩
  have hmb : R m b := hm.2 b hb
  exact hne (hR.2.1 b m hbm hmb)
```
最小元なら極小元です。

### 11. 全順序では極大元が最大元になる
半順序一般では逆は成り立ちません。比較可能性がどこで必要なのか確認します。
```lean
example {α : Type*} {R : α → α → Prop} {B : Set α} {m : α} (hR : TextII.IsPartialRel R) (ht : TextII.IsTotalRel R) (hm : TextII.MaximalIn R B m) : TextII.GreatestIn R B m := by
  classical
  refine ⟨hm.1, ?_⟩
  intro b hb
  rcases ht b m with hbm | hmb
  exact hbm
  by_cases heq : m = b
  subst b
  exact hR.1 m
  exfalso
  exact hm.2 ⟨b, hb, hmb, heq⟩
```
全順序では最大元と極大元が一致します。

### 12. 一点を除いた集合は真部分集合
真部分集合全体 properSets X を定義します。元 a を一つ除けば真部分集合になります。
```lean
example {α : Type*} (X : Set α) (a : α) (ha : a ∈ X) : X \ {a} ∈ TextII.properSets X := by
  change (X \ {a}) ⊆ X ∧ (X \ {a}) ≠ X
  constructor
  intro x hx
  exact hx.1
  intro heq
  rw [← heq] at ha
  exact ha.2 (Set.mem_singleton_iff.mpr rfl)
```
a が X に属していたことが非等号の根拠です。

### 13. 一点を除いた真部分集合は極大
真部分集合をさらに大きくすると、除いた元を加えることになり X 自身になってしまいます。
```lean
example {α : Type*} (X : Set α) (a : α) (ha : a ∈ X) : TextII.MaximalIn (fun S T : Set α => S ⊆ T) (TextII.properSets X) (X \ {a}) := by
  classical
  refine ⟨TextII.omitProper X a ha, ?_⟩
  intro h
  rcases h with ⟨T, hT, hsub, hne⟩
  change T ⊆ X ∧ T ≠ X at hT
  apply hne
  apply Set.Subset.antisymm hsub
  intro x hx
  change x ∈ X ∧ x ∉ ({a} : Set α)
  refine ⟨hT.1 hx, ?_⟩
  intro hxa
  have heq : x = a := Set.mem_singleton_iff.mp hxa
  subst x
  apply hT.2
  apply Set.Subset.antisymm hT.1
  intro y hy
  by_cases hyEq : y = a
  subst y
  exact hx
  apply hsub
  exact ⟨hy, fun h => hyEq (Set.mem_singleton_iff.mp h)⟩
```
具体例の三つの極大元を一つの一般定理から得られます。

### 14. 例12.3：1,2 からなる極大元
X3 から 3 を除くと 1,2 だけが残ります。
```lean
example : TextII.MaximalIn (fun S T : Set ℕ => S ⊆ T) (TextII.properSets TextII.X3) (TextII.X3 \ {3}) := by
  apply TextII.omitMaximal
  norm_num [TextII.X3, Set.mem_insert_iff, Set.mem_singleton_iff]
```
三つの極大元はいずれも互いに比較不能です。

### 15. 例12.3：1,3 からなる極大元
X3 から 2 を除くと 1,3 だけが残ります。
```lean
example : TextII.MaximalIn (fun S T : Set ℕ => S ⊆ T) (TextII.properSets TextII.X3) (TextII.X3 \ {2}) := by
  apply TextII.omitMaximal
  norm_num [TextII.X3, Set.mem_insert_iff, Set.mem_singleton_iff]
```
三つの極大元はいずれも互いに比較不能です。

### 16. 例12.3：2,3 からなる極大元
X3 から 1 を除くと 2,3 だけが残ります。
```lean
example : TextII.MaximalIn (fun S T : Set ℕ => S ⊆ T) (TextII.properSets TextII.X3) (TextII.X3 \ {1}) := by
  apply TextII.omitMaximal
  norm_num [TextII.X3, Set.mem_insert_iff, Set.mem_singleton_iff]
```
三つの極大元はいずれも互いに比較不能です。

### 17. 台集合を制限すると上界が存在しない
X の真部分集合を台集合とします。異なる二元を除いた二集合をともに含む真部分集合はありません。
```lean
example {α : Type*} (X : Set α) (a b : α) (hne : a ≠ b) : ¬ ∃ T ∈ TextII.properSets X, X \ {a} ⊆ T ∧ X \ {b} ⊆ T := by
  classical
  intro h
  rcases h with ⟨T, hT, haT, hbT⟩
  change T ⊆ X ∧ T ≠ X at hT
  apply hT.2
  apply Set.Subset.antisymm hT.1
  intro x hx
  by_cases hxa : x = a
  subst x
  apply hbT
  exact ⟨hx, fun h => hne (Set.mem_singleton_iff.mp h)⟩
  apply haT
  exact ⟨hx, fun h => hxa (Set.mem_singleton_iff.mp h)⟩
```
上界や上限は台集合に依存します。

### 18. 例12.3：真部分集合全体に最大元はない
X に異なる二元がある場合、真部分集合全体に最大元は存在しません。教科書の X3 に適用できます。
```lean
example {α : Type*} (X : Set α) (a b : α) (ha : a ∈ X) (hb : b ∈ X) (hne : a ≠ b) : ¬ ∃ m, TextII.GreatestIn (fun S T : Set α => S ⊆ T) (TextII.properSets X) m := by
  intro h
  rcases h with ⟨m, hm⟩
  apply TextII.noUpperOmissions X a b hne
  refine ⟨m, hm.1, ?_, ?_⟩
  exact hm.2 _ (TextII.omitProper X a ha)
  exact hm.2 _ (TextII.omitProper X b hb)
```
極大元が存在しても最大元が存在するとは限りません。

### 19. 上限の一意性
上界は B の元である必要がありません。上限は上界全体の最小元です。
```lean
example {α : Type*} {R : α → α → Prop} {B : Set α} {s t : α} (hR : TextII.IsPartialRel R) (hs : TextII.SupIn R B s) (ht : TextII.SupIn R B t) : s = t := by
  have hst : R s t := hs.2 t ht.1
  have hts : R t s := ht.2 s hs.1
  exact hR.2.1 s t hst hts
```
最大元の一意性の証明と比較しましょう。

### 20. 下限の一意性
下限は下界全体の最大元です。上限の双対を証明します。
```lean
example {α : Type*} {R : α → α → Prop} {B : Set α} {s t : α} (hR : TextII.IsPartialRel R) (hs : TextII.InfIn R B s) (ht : TextII.InfIn R B t) : s = t := by
  have hst : R s t := ht.2 s hs.1
  have hts : R t s := hs.2 t ht.1
  exact hR.2.1 s t hst hts
```
上限と下限のどちらも存在すれば一意です。

### 21. 最大元なら上限
最大元なら上限です。この含意には実は半順序性の仮定さえ不要です。
```lean
example {α : Type*} {R : α → α → Prop} {B : Set α} {m : α} (hm : TextII.GreatestIn R B m) : TextII.SupIn R B m := by
  constructor
  exact hm.2
  intro u hu
  exact hu m hm.1
```
最大元の所属条件が重要です。

### 22. 集合に属する上限なら最大元
上限が集合の元であるという条件を加えます。
```lean
example {α : Type*} {R : α → α → Prop} {B : Set α} {s : α} (hs : TextII.SupIn R B s) (hmem : s ∈ B) : TextII.GreatestIn R B s := by
  exact ⟨hmem, hs.1⟩
```
上限と最大元の違いは所属条件です。

### 23. 最小元なら下限
上限に関する定理の双対です。
```lean
example {α : Type*} {R : α → α → Prop} {B : Set α} {m : α} (hm : TextII.LeastIn R B m) : TextII.InfIn R B m := by
  constructor
  exact hm.2
  intro l hl
  exact hl m hm.1
```
最小元なら下限でもあります。

### 24. 集合に属する下限なら最小元
下限が集合に属するとき最小元です。
```lean
example {α : Type*} {R : α → α → Prop} {B : Set α} {s : α} (hs : TextII.InfIn R B s) (hmem : s ∈ B) : TextII.LeastIn R B s := by
  exact ⟨hmem, hs.1⟩
```
下限の存在だけからは最小元の存在は言えません。

### 25. 一点集合二つの上界の条件
本文177ページの例を Set ℕ 全体で考えます。教科書の台集合は 1,2,3 の冪集合なので、そこでの上界はさらにその部分集合に制限されます。
```lean
example (U : Set ℕ) : TextII.Upper (fun S T : Set ℕ => S ⊆ T) TextII.singletons12 U ↔ (1 ∈ U ∧ 2 ∈ U) := by
  constructor
  intro h
  have h1 : ({1} : Set ℕ) ⊆ U := h {1} (Or.inl rfl)
  have h2 : ({2} : Set ℕ) ⊆ U := h {2} (Or.inr rfl)
  constructor
  exact h1 (Set.mem_singleton_iff.mpr rfl)
  exact h2 (Set.mem_singleton_iff.mpr rfl)
  intro h S hS x hx
  change S = ({1} : Set ℕ) ∨ S = {2} at hS
  rcases hS with heq | heq
  subst S
  have he : x = 1 := Set.mem_singleton_iff.mp hx
  subst x
  exact h.1
  subst S
  have he : x = 2 := Set.mem_singleton_iff.mp hx
  subst x
  exact h.2
```
上界は 1 と 2 を含む集合です。

### 26. 一点集合二つの上限
上界のうち最小の集合は 1 と 2 だけを含む集合です。
```lean
example : TextII.SupIn (fun S T : Set ℕ => S ⊆ T) TextII.singletons12 ({1, 2} : Set ℕ) := by
  constructor
  apply (TextII.singletonUpperIff _).mpr
  constructor
  simp
  simp
  intro U hU x hx
  have h := (TextII.singletonUpperIff U).mp hU
  change x = 1 ∨ x = 2 at hx
  rcases hx with heq | heq
  subst x
  exact h.1
  subst x
  exact h.2
```
この集合は元の二つの一点集合のどちらでもありません。

### 27. 確認問題：下界は空集合だけ
本文177ページの確認問題です。二つの一点集合の共通部分は空集合です。
```lean
example (L : Set ℕ) : TextII.Lower (fun S T : Set ℕ => S ⊆ T) TextII.singletons12 L ↔ L = ∅ := by
  constructor
  intro h
  have h1 : L ⊆ ({1} : Set ℕ) := h {1} (Or.inl rfl)
  have h2 : L ⊆ ({2} : Set ℕ) := h {2} (Or.inr rfl)
  apply Set.Subset.antisymm
  intro x hx
  have he1 : x = 1 := Set.mem_singleton_iff.mp (h1 hx)
  have he2 : x = 2 := Set.mem_singleton_iff.mp (h2 hx)
  exfalso
  omega
  exact Set.empty_subset L
  intro h
  subst L
  intro S hS
  exact Set.empty_subset S
```
下界全体は空集合だけを元とする集合です。

### 28. 確認問題：下限は空集合
下界は空集合しか存在しないので、その下限も空集合です。
```lean
example : TextII.InfIn (fun S T : Set ℕ => S ⊆ T) TextII.singletons12 (∅ : Set ℕ) := by
  constructor
  exact (TextII.singletonLowerIff ∅).mpr rfl
  intro L hL
  have he : L = ∅ := (TextII.singletonLowerIff L).mp hL
  subst L
  exact Set.empty_subset ∅
```
台集合を教科書の冪集合に制限しても結果は同じです。

### 29. 開区間：上界候補より大きい点を作る
u が負の場合もあるので max u 0 を使います。中点を選ぶ数学的な理由を考えます。
```lean
example (u : ℝ) (hu : u < 1) : ∃ x ∈ Set.Ioo (0 : ℝ) 1, u < x := by
  have h0 : (0 : ℝ) ≤ max u 0 := le_max_right u 0
  have h1 : u ≤ max u 0 := le_max_left u 0
  have hz : (0 : ℝ) < 1 := zero_lt_one
  have ht : max u 0 < 1 := max_lt_iff.mpr ⟨hu, hz⟩
  refine ⟨(max u 0 + 1) / 2, ?_, ?_⟩
  constructor
  linarith
  linarith
  linarith
```
この点は u が上界でないことの反例になります。

### 30. 開区間 (0,1) の上限は1
上限 1 は区間に属しません。上界の最小性を反例で確認します。
```lean
example : TextII.SupIn (fun a b : ℝ => a ≤ b) (Set.Ioo 0 1) 1 := by
  constructor
  intro x hx
  exact le_of_lt hx.2
  intro u hu
  by_contra h
  have hu1 : u < 1 := lt_of_not_ge h
  rcases TextII.intervalWitness u hu1 with ⟨x, hx, hux⟩
  have hle : x ≤ u := hu x hx
  linarith
```
上限は集合に属する必要がないことが分かります。

### 31. 開区間の反転
区間 (0,1) は x を 1-x に移しても区間内に残ります。
```lean
example (x : ℝ) (hx : x ∈ Set.Ioo (0 : ℝ) 1) : 1 - x ∈ Set.Ioo (0 : ℝ) 1 := by
  have hx0 : 0 < x := hx.1
  have hx1 : x < 1 := hx.2
  constructor
  linarith
  linarith
```
上限の反例を下限の反例に変換するための準備です。

### 32. 開区間 (0,1) の下限は0
上限の証明を反転して下限を示します。
```lean
example : TextII.InfIn (fun a b : ℝ => a ≤ b) (Set.Ioo 0 1) 0 := by
  constructor
  intro x hx
  exact le_of_lt hx.1
  intro l hl
  by_contra h
  have hp : 0 < l := lt_of_not_ge h
  have hu : 1 - l < (1 : ℝ) := sub_lt_self 1 hp
  rcases TextII.intervalWitness (1 - l) hu with ⟨x, hx, hux⟩
  have hy : 1 - x ∈ Set.Ioo (0 : ℝ) 1 := TextII.reflectInterval x hx
  have hle : l ≤ 1 - x := hl _ hy
  linarith
```
下限 0 も区間に属しません。

### 33. 演習12.4-A：冪集合の最大元
教科書の二元集合の例を一般の集合 X に拡張します。
```lean
example {α : Type*} (X : Set α) : TextII.GreatestIn (fun S T : Set α => S ⊆ T) (Set.powerset X) X := by
  constructor
  intro x hx
  exact hx
  intro S hS
  exact hS
```
冪集合の最大元は X です。

### 34. 演習12.4-B：冪集合の最小元
空集合は冪集合の元で、すべての元以下にあります。
```lean
example {α : Type*} (X : Set α) : TextII.LeastIn (fun S T : Set α => S ⊆ T) (Set.powerset X) ∅ := by
  constructor
  exact Set.empty_subset X
  intro S hS
  exact Set.empty_subset S
```
冪集合の最小元は空集合です。

### 35. 一点集合の包含の補助定理
一点集合が冪集合に属する条件を復習します。
```lean
example {α : Type*} (X : Set α) (a : α) (ha : a ∈ X) : ({a} : Set α) ∈ Set.powerset X := by
  intro x hx
  have heq : x = a := Set.mem_singleton_iff.mp hx
  subst x
  exact ha
```
この補助定理を使うと反例の所属条件が簡単になります。

### 36. 演習12.4-C：冪集合は全順序でない
比較不能な二元を具体的に選びます。二つの一点集合を考えます。
```lean
example : ¬ (∀ S ∈ Set.powerset TextII.X2, ∀ T ∈ Set.powerset TextII.X2, S ⊆ T ∨ T ⊆ S) := by
  intro h
  have h1 : (1 : ℕ) ∈ TextII.X2 := Or.inl rfl
  have h2 : (2 : ℕ) ∈ TextII.X2 := Or.inr rfl
  have hs : ({1} : Set ℕ) ∈ Set.powerset TextII.X2 := TextII.singletonSubset TextII.X2 1 h1
  have ht : ({2} : Set ℕ) ∈ Set.powerset TextII.X2 := TextII.singletonSubset TextII.X2 2 h2
  rcases h _ hs _ ht with hst | hts
  have he : (1 : ℕ) = 2 := Set.mem_singleton_iff.mp (hst (Set.mem_singleton_iff.mpr rfl))
  omega
  have he : (2 : ℕ) = 1 := Set.mem_singleton_iff.mp (hts (Set.mem_singleton_iff.mpr rfl))
  omega
```
半順序であることと全順序であることは異なります。

### 37. 最小公倍数12の整除条件
演習12.5の準備です。最小公倍数の数学的な性質を利用します。
```lean
example (u : ℕ) : 12 ∣ u ↔ (4 ∣ u ∧ 6 ∣ u) := by
  have h : Nat.lcm 4 6 = 12 := rfl
  rw [← h]
  exact Nat.lcm_dvd_iff
```
12 の倍数であることと 4 と 6 の公倍数であることが同値です。

### 38. 演習12.5-A：上界は12の正の倍数
教科書に合わせ台集合を正の自然数にします。0 は上界候補に含まれません。
```lean
example (u : TextII.PosNat) : TextII.Upper TextII.dvdOrder TextII.B46 u ↔ 12 ∣ u.val := by
  constructor
  intro h
  have h4 : TextII.dvdOrder TextII.p4 u := h TextII.p4 (Or.inl rfl)
  have h6 : TextII.dvdOrder TextII.p6 u := h TextII.p6 (Or.inr rfl)
  apply (TextII.dvd12Iff u.val).mpr
  exact ⟨h4, h6⟩
  intro h b hb
  have hd := (TextII.dvd12Iff u.val).mp h
  change b = TextII.p4 ∨ b = TextII.p6 at hb
  rcases hb with heq | heq
  subst b
  exact hd.1
  subst b
  exact hd.2
```
上界全体は 12,24,36,... です。

### 39. 演習12.5-B：整除順序での上限は12
通常の大小ではなく整除関係における上限です。
```lean
example : TextII.SupIn TextII.dvdOrder TextII.B46 TextII.p12 := by
  constructor
  apply (TextII.upper46Iff TextII.p12).mpr
  change (12 : ℕ) ∣ 12
  decide
  intro u hu
  exact (TextII.upper46Iff u).mp hu
```
最小公倍数は整除関係での上限です。

### 40. 演習12.5-C準備：12は集合に属さない
上限12は元の集合の元ではありません。
```lean
example : TextII.p12 ∉ TextII.B46 := by
  intro h
  change TextII.p12 = TextII.p4 ∨ TextII.p12 = TextII.p6 at h
  rcases h with heq | heq
  have hn : (12 : ℕ) = 4 := congrArg Subtype.val heq
  norm_num at hn
  have hn : (12 : ℕ) = 6 := congrArg Subtype.val heq
  norm_num at hn
```
上限が存在しても最大元とは限りません。

### 41. 演習12.5-C：最大元は存在しない
個別の計算ではなく一般定理を再利用します。最大元、上限、半順序のつながりを確認しましょう。
```lean
example : ¬ ∃ m, TextII.GreatestIn TextII.dvdOrder TextII.B46 m := by
  intro h
  rcases h with ⟨m, hm⟩
  have hs : TextII.SupIn TextII.dvdOrder TextII.B46 m := TextII.greatestSup hm
  have heq : m = TextII.p12 := TextII.supUnique TextII.dvdPartial hs TextII.sup46
  subst m
  exact TextII.p12NotMem hm.1
```
順序関係の総仕上げです。次は写像を学びます。
