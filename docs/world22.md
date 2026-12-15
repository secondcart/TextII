# 第22ワールド：素朴な集合論の限界

第35回・Math215 第II巻 第22章（本文234〜237ページ、演習22.1）に対応。

## 学習方針

通常の Set α は型 α の元に範囲を限定した述語です。今回の E : U → U → Prop は集合論の所属を抽象化する関係で、U が ZFC の集合全体だという主張ではありません。Unrestricted は教材用の高階論理による抽象化であり、一階の公理図式そのものではありません。BoundedRussellSpec は条件を記述し、その存在は別途仮定します。

演習22.1(1)は説明問題です。第14問の解説で、無制限な内包原理が否定される仮定であることを確認します。第20問は演習22.1(2)です。正則性公理を仮定せずに Russell の逆理を導きます。toyMem は ZFC のモデルではありません。#print axioms による依存性の確認は補助教材で行います。特定の矛盾を回避することは ZFC 全体の無矛盾性の証明ではありません。

## 1. 限定された集合形成：所属条件

既にある集合 A の中から条件 P を満たす元だけを集めます。所属条件は A への所属と P の連言です。

```lean
example {α : Type*} (A : Set α) (P : α → Prop) (x : α) : x ∈ TextII.restrictSet A P ↔ x ∈ A ∧ P x := by
  rfl
```

条件による部分集合の形成では、調べる範囲が A に限定されています。

## 2. 限定して作った集合は元の集合の部分集合

限定して作った集合は元の集合の部分集合。仮定と目標の意味を一つずつ確かめましょう。

```lean
example {α : Type*} (A : Set α) (P : α → Prop) : TextII.restrictSet A P ⊆ A := by
  intro x hx
  change x ∈ A ∧ P x at hx
  exact hx.1
```

限定して作った集合は元の集合の部分集合を証明できました。

## 3. 限定した集合に属することを証明する

限定した集合に属することを証明する。仮定と目標の意味を一つずつ確かめましょう。

```lean
example {α : Type*} (A : Set α) (P : α → Prop) (x : α) (hx : x ∈ A) (hp : P x) : x ∈ TextII.restrictSet A P := by
  apply (TextII.memRestrictSet A P x).mpr
  exact ⟨hx, hp⟩
```

限定した集合に属することを証明するを証明できました。

## 4. 具体例：2は限定した集合に属する

−3 以上 3 以下の整数から非負の元だけを取り出します。2 は元の集合に属し、さらに非負です。

```lean
example : (2 : ℤ) ∈ TextII.nonnegativeSmallInts := by
  change (-3 ≤ (2 : ℤ) ∧ 2 ≤ 3) ∧ 0 ≤ 2
  norm_num
```

具体例：2は限定した集合に属するを証明できました。

## 5. 具体例：−2は条件を満たさない

具体例：−2は条件を満たさない。仮定と目標の意味を一つずつ確かめましょう。

```lean
example : (-2 : ℤ) ∉ TextII.nonnegativeSmallInts := by
  change ¬ ((-3 ≤ (-2 : ℤ) ∧ -2 ≤ 3) ∧ 0 ≤ -2)
  norm_num
```

具体例：−2は条件を満たさないを証明できました。

## 6. 具体例：4は出発点の集合に属さない

具体例：4は出発点の集合に属さない。仮定と目標の意味を一つずつ確かめましょう。

```lean
example : (4 : ℤ) ∉ TextII.nonnegativeSmallInts := by
  change ¬ ((-3 ≤ (4 : ℤ) ∧ 4 ≤ 3) ∧ 0 ≤ 4)
  norm_num
```

具体例：4は出発点の集合に属さないを証明できました。

## 7. 型で限定された内包的記法

Set ℤ と書いた時点で、対象は整数に限られます。すべての集合に対する無制限な内包ではありません。

```lean
example (x : ℤ) : x ∈ TextII.allNonnegativeInts ↔ 0 ≤ x := by
  rfl
```

型で限定された内包的記法を証明できました。

## 8. 写像のグラフへの所属

写像のグラフは直積の部分集合です。前に定義した graphOf を再利用します。

```lean
example {α β : Type*} (f : α → β) (x : α) : (x, f x) ∈ TextII.graphOf f := by
  rfl
```

写像のグラフへの所属を証明できました。

## 9. グラフは直積の冪集合の元

写像をグラフとして扱えば、直積の冪集合から条件を満たす候補を選ぶという集合論的な構成につながります。ここでは Lean の型と既存の関数を使います。

```lean
example {α β : Type*} (f : α → β) : TextII.graphOf f ∈ Set.powerset (Set.univ : Set (α × β)) := by
  change TextII.graphOf f ⊆ (Set.univ : Set (α × β))
  intro p hp
  exact True.intro
```

グラフは直積の冪集合の元を証明できました。

## 10. Russellの条件に自分自身を代入する

E x y は抽象的な所属関係です。RussellSpec は満たすべき条件を表すだけで、そのような R の存在を認めてはいません。

```lean
example {U : Type*} (E : U → U → Prop) (R : U) (hR : TextII.RussellSpec E R) : E R R ↔ ¬ E R R := by
  exact hR R
```

Russellの条件に自分自身を代入するを証明できました。

## 11. Russellの逆理：仮定から矛盾

Russellの逆理：仮定から矛盾。仮定と目標の意味を一つずつ確かめましょう。

```lean
example {U : Type*} (E : U → U → Prop) (R : U) (hR : TextII.RussellSpec E R) : False := by
  have h : E R R ↔ ¬ E R R := TextII.russellSelf E R hR
  exact TextII.cantorNotIffNot (E R R) h
```

矛盾は RussellSpec を満たす R を仮定したことから生じます。正則性公理は仮定していません。

## 12. Russellの条件を満たす対象は存在しない

Russellの条件を満たす対象は存在しない。仮定と目標の意味を一つずつ確かめましょう。

```lean
example {U : Type*} (E : U → U → Prop) : ¬ ∃ R : U, TextII.RussellSpec E R := by
  intro h
  rcases h with ⟨R, hR⟩
  exact TextII.russellContradiction E R hR
```

Russellの条件を満たす対象は存在しないを証明できました。

## 13. 無制限な内包からRussellの条件を得る

Unrestricted は条件を表す述語 P 全体を量化する教材用の高階論理による抽象化です。一階の公理図式そのものではありません。

```lean
example {U : Type*} (E : U → U → Prop) (h : TextII.Unrestricted E) : ∃ R : U, TextII.RussellSpec E R := by
  exact h (fun x => ¬ E x x)
```

無制限な内包からRussellの条件を得るを証明できました。

## 14. 演習22.1(1)：無制限な内包原理は成立しない

演習22.1(1)は本来説明問題です。ここではその答えを命題として証明します。否定すべきなのは論理そのものではなく、任意の条件から集合が存在するという仮定です。

```lean
example {U : Type*} (E : U → U → Prop) : ¬ TextII.Unrestricted E := by
  intro h
  have hex : ∃ R : U, TextII.RussellSpec E R := TextII.unrestrictedGivesRussell E h
  exact TextII.noRussellObject E hex
```

条件を記述できることと、その条件を満たす集合が存在することは別です。無制限な内包原理が矛盾の原因です。

## 15. 無制限な内包を仮定すると普遍集合が得られる

無制限な内包を仮定すると普遍集合が得られる。仮定と目標の意味を一つずつ確かめましょう。

```lean
example {U : Type*} (E : U → U → Prop) (h : TextII.Unrestricted E) : ∃ V : U, ∀ x : U, E x V := by
  rcases h (fun x => x = x) with ⟨V, hV⟩
  refine ⟨V, ?_⟩
  intro x
  exact (hV x).mpr rfl
```

これは内包原理を仮定した場合の帰結であり、普遍集合が無条件に存在するという主張ではありません。

## 16. 限定されたRussellの条件

出発点 A に限定すると、R への所属は A への所属と自己所属の否定の連言になります。R の存在は hR を通じて仮定します。

```lean
example {U : Type*} (E : U → U → Prop) (A R x : U) (hR : TextII.BoundedRussellSpec E A R) : E x R ↔ E x A ∧ ¬ E x x := by
  exact hR x
```

限定されたRussellの条件を証明できました。

## 17. 補充演習A：R(A)はAの部分集合

補充演習A：R(A)はAの部分集合。仮定と目標の意味を一つずつ確かめましょう。

```lean
example {U : Type*} (E : U → U → Prop) (A R : U) (hR : TextII.BoundedRussellSpec E A R) : TextII.ObjectSubset E R A := by
  intro x hx
  have h : E x A ∧ ¬ E x x := (hR x).mp hx
  exact h.1
```

補充演習A：R(A)はAの部分集合を証明できました。

## 18. 限定されたRussellの対象も自己所属しない

限定されたRussellの対象も自己所属しない。仮定と目標の意味を一つずつ確かめましょう。

```lean
example {U : Type*} (E : U → U → Prop) (A R : U) (hR : TextII.BoundedRussellSpec E A R) : ¬ E R R := by
  intro hRR
  have h : E R A ∧ ¬ E R R := (hR R).mp hRR
  exact h.2 hRR
```

この自己所属の否定は限定されたRussellの条件から導いたもので、一般の対象について正則性を仮定したものではありません。

## 19. 追加仮定の下で自己所属と否定が同値になる

R が A に属するという追加仮定 hRA を用いて、自己所属とその否定の同値を証明します。逆方向で hRA が必要になることを確認しましょう。

```lean
example {U : Type*} (E : U → U → Prop) (A R : U) (hR : TextII.BoundedRussellSpec E A R) (hRA : E R A) : E R R ↔ ¬ E R R := by
  constructor
  intro hRR
  have h : E R A ∧ ¬ E R R := (hR R).mp hRR
  exact h.2
  intro hnRR
  have h : E R A ∧ ¬ E R R := ⟨hRA, hnRR⟩
  exact (hR R).mpr h
```

追加仮定の下で自己所属と否定が同値になるを証明できました。

## 20. 演習22.1(2)：R(A)はAの元ではない

演習22.1(2)：R(A)はAの元ではない。仮定と目標の意味を一つずつ確かめましょう。

```lean
example {U : Type*} (E : U → U → Prop) (A R : U) (hR : TextII.BoundedRussellSpec E A R) : ¬ E R A := by
  intro hRA
  have hi : E R R ↔ ¬ E R R := TextII.boundedRussellIff E A R hR hRA
  exact TextII.cantorNotIffNot (E R R) hi
```

否定されたのは R の存在ではなく R が A に属するという追加仮定です。

## 21. 部分集合であることと元でないことは両立する

部分集合であることと元でないことは両立する。仮定と目標の意味を一つずつ確かめましょう。

```lean
example {U : Type*} (E : U → U → Prop) (A R : U) (hR : TextII.BoundedRussellSpec E A R) : TextII.ObjectSubset E R A ∧ ¬ E R A := by
  constructor
  exact TextII.boundedRussellSubset E A R hR
  exact TextII.boundedRussellNotMem E A R hR
```

部分集合であることと元でないことは両立するを証明できました。

## 22. 具体例：空集合は空集合だけを含む集合に属する

false を空集合、true を空集合だけを含む集合に見立てます。これは二対象の関係の例であり、ZFC のモデルではありません。

```lean
example : TextII.toyMem false true := by
  change false = false ∧ true = true
  exact ⟨rfl, rfl⟩
```

具体例：空集合は空集合だけを含む集合に属するを証明できました。

## 23. 具体例：二つの対象に自己所属はない

具体例：二つの対象に自己所属はない。仮定と目標の意味を一つずつ確かめましょう。

```lean
example (x : Bool) : ¬ TextII.toyMem x x := by
  cases x <;> simp [TextII.toyMem]
```

具体例：二つの対象に自己所属はないを証明できました。

## 24. 具体例：R(A)=Aとなる場合

具体例：R(A)=Aとなる場合。仮定と目標の意味を一つずつ確かめましょう。

```lean
example : TextII.BoundedRussellSpec TextII.toyMem true true := by
  intro x
  change TextII.toyMem x true ↔ TextII.toyMem x true ∧ ¬ TextII.toyMem x x
  constructor
  intro hx
  exact ⟨hx, TextII.toyNoSelf x⟩
  intro hx
  exact hx.1
```

この小さな関係では A=true を選ぶと R も true で条件を満たします。

## 25. 具体例：包含と非所属を同時に証明する

具体例：包含と非所属を同時に証明する。仮定と目標の意味を一つずつ確かめましょう。

```lean
example : TextII.ObjectSubset TextII.toyMem true true ∧ ¬ TextII.toyMem true true := by
  exact TextII.boundedRussellBoth TextII.toyMem true true TextII.toyBounded
```

具体例：包含と非所属を同時に証明するを証明できました。

## 26. 補充演習B：限定された集合形成から普遍集合を否定する

hSep は今回必要な限定されたRussellの条件を満たす対象の存在仮定です。任意の関係 E がこの条件を満たすとは主張していません。

```lean
example {U : Type*} (E : U → U → Prop) (hSep : ∀ A : U, ∃ R : U, TextII.BoundedRussellSpec E A R) : ¬ ∃ V : U, ∀ x : U, E x V := by
  intro h
  rcases h with ⟨V, hV⟩
  rcases hSep V with ⟨R, hR⟩
  have hn : ¬ E R V := TextII.boundedRussellNotMem E V R hR
  exact hn (hV R)
```

限定された集合形成の存在を仮定すると、すべての対象を含む対象は存在しません。

## 27. 補充演習C：Russellの逆理を直接証明する

補充演習C：Russellの逆理を直接証明する。仮定と目標の意味を一つずつ確かめましょう。

```lean
example {U : Type*} (E : U → U → Prop) (R : U) (hR : TextII.RussellSpec E R) : False := by
  have hi : E R R ↔ ¬ E R R := hR R
  have hn : ¬ E R R := fun hp => (hi.mp hp) hp
  have hp : E R R := hi.mpr hn
  exact hn hp
```

論理の矛盾まで一つの証明で示しました。特定の矛盾を避けることと、ZFC全体の無矛盾性を証明することは異なります。次はZFCの公理を眺めます。

