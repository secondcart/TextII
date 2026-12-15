# 第25ワールド：自然数を集合から作る

第38回・Math215 第II巻 第25章（本文252〜257ページ、演習25.1の全6問）に対応。

## 学習方針

0 = ∅、1 = {∅}、2 = {∅, {∅}}、3 = {∅, {∅}, {∅, {∅}}}。後者は S(n) = n ∪ {n}。0と1、所属と包含は区別します。自然数に必要な構造・性質を学びます。

第23回の EmptySpec と SuccessorSpec を再利用し、後者写像については SuccMapSpec E s := ∀ x, SuccessorSpec E x (s x) と定義します。E x y は集合論的な所属を表し、Set U の所属 x ∈ I は別の関係です。空集合と後者の存在は仮定として扱います。ZFC内部で自然数全体を完全に構成したわけではありません。

帰納的集合 I の帰納的部分集合全体の共通部分を ω とします。I 自身が候補に含まれるため ω ⊆ I。任意の帰納的集合 K について I ∩ K が候補なので ω ⊆ K。これが最小性です。分出に対応する性質 P の集合を使い、最小性から帰納法を導きます。

教科書の ℕ₀ は0を含み、ℕ は正の自然数です。Lean の ℕ は0を含みます。omegaOf は集合、omega はタクティクであり異なります。教材用 natMem m n := m < n は既存の Nat を使った模型です。大小関係の厳密な全順序性と通常の加法順序の一致の集合論的証明は講座に従い省略します。

Peanoの性質のうち、0と後者についての閉性・帰納法・後者が0と異なること・後者の単射性を扱います。抽象的な後者の単射性は setSuccInjective とし、第17回の Nat.succ の succInjective と区別します。正則性から二元循環の不存在を使います。Lean の Nat は帰納型です。補助教材に独自の帰納型 MyNat と Nat.rec の比較を収録します。

加法の再帰規則 n + 0 = n、n + S(k) = S(n+k) を addRec で表します。演習25.1(6) は再帰規則だけで計算します。再帰定理そのものは証明せず、再帰的関数定義を使います。補充演習では Nat.rec による帰納法で通常の加法との一致を示します。再帰は定義、帰納法は証明です。一階のPeano算術の公理図式と Lean の帰納原理は異なります。

## 演習25.1の対応

(1) 3の所属条件と空集合による表示。 (2) 所属と包含の両方。 (3) 0、1、2だけの集合が帰納的でないこと。 (4) ω の元のすべての元が ω に属すること。 (5) 1からの帰納法。 (6) 再帰規則による2+2=4。

## 確認テスト

1. von Neumannの0は何か。
2. 3の元は何か。
3. 後者の定義は何か。
4. 帰納的集合の条件は何か。
5. ω はどのように構成するか。
6. 集合論的帰納法の根拠は何か。
7. 1∈2 と 1⊆2 はどちらが成立するか。
8. S(m)=S(n) なら m=n という性質の名前は何か。
9. 加法の再帰規則は何か。
10. 集合論の ω と Lean の Nat の構成は同じか。

解答：1. 空集合。2. 0、1、2。3. n∪{n}。4. 0を含み後者について閉じる。5. 帰納的部分集合の共通部分。6. 最小性。7. 両方。8. 単射性。9. n+0=n、n+S(k)=S(n+k)。10. 異なるが基本的な性質を共有する。

## 1. 集合自身は後者に属する

前のワールドの SuccessorSpec は一つの後者の条件です。SuccMapSpec はそれを全入力に要求します。E は抽象的な所属関係です。

```lean
example {U : Type*} (E : U → U → Prop) (s : U → U) (hs : TextII.SuccMapSpec E s) (x : U) : E x (s x) := by
  apply (hs x x).mpr
  right
  rfl
```

集合自身は後者に属するを証明できました。

## 2. 元の集合の元は後者にも属する

元の集合の元は後者にも属する。仮定と証明目標を確認しましょう。

```lean
example {U : Type*} (E : U → U → Prop) (s : U → U) (hs : TextII.SuccMapSpec E s) (x y : U) (hy : E y x) : E y (s x) := by
  apply (hs x y).mpr
  left
  exact hy
```

元の集合の元は後者にも属するを証明できました。

## 3. 1 の唯一の元は0

0 は空集合、1 は空集合を唯一の元として持つ集合です。存在を仮定した z と s を使って所属条件を証明します。

```lean
example {U : Type*} (E : U → U → Prop) (z : U) (s : U → U) (hz : TextII.EmptySpec E z) (hs : TextII.SuccMapSpec E s) (x : U) : E x (TextII.oneOf z s) ↔ x = z := by
  change E x (s z) ↔ x = z
  rw [hs z x]
  have hn : ¬ E x z := hz x
  simp [hn]
```

1 の唯一の元は0を証明できました。

## 4. 2 の元は0と1

2 の元は0と1。仮定と証明目標を確認しましょう。

```lean
example {U : Type*} (E : U → U → Prop) (z : U) (s : U → U) (hz : TextII.EmptySpec E z) (hs : TextII.SuccMapSpec E s) (x : U) : E x (TextII.twoOf z s) ↔ x = z ∨ x = TextII.oneOf z s := by
  change E x (s (TextII.oneOf z s)) ↔ x = z ∨ x = TextII.oneOf z s
  rw [hs (TextII.oneOf z s) x]
  rw [TextII.memOne E z s hz hs x]
```

2 の元は0と1を証明できました。

## 5. 演習25.1(1)：3 の元は0、1、2

演習25.1(1)：3 の元は0、1、2。仮定と証明目標を確認しましょう。

```lean
example {U : Type*} (E : U → U → Prop) (z : U) (s : U → U) (hz : TextII.EmptySpec E z) (hs : TextII.SuccMapSpec E s) (x : U) : E x (TextII.threeOf z s) ↔ (x = z ∨ x = TextII.oneOf z s) ∨ x = TextII.twoOf z s := by
  change E x (s (TextII.twoOf z s)) ↔ (x = z ∨ x = TextII.oneOf z s) ∨ x = TextII.twoOf z s
  rw [hs (TextII.twoOf z s) x]
  rw [TextII.memTwo E z s hz hs x]
```

3 は0、1、2を元に持ちます。0は空集合、1は0だけを含む集合、2は0と1を含む集合なので、これらを代入すれば空集合と中括弧だけの表示になります。

## 6. 演習25.1(2)-A：1 は2の元

演習25.1(2)-A：1 は2の元。仮定と証明目標を確認しましょう。

```lean
example {U : Type*} (E : U → U → Prop) (z : U) (s : U → U) (hs : TextII.SuccMapSpec E s) : E (TextII.oneOf z s) (TextII.twoOf z s) := by
  change E (TextII.oneOf z s) (s (TextII.oneOf z s))
  exact TextII.selfMemSucc E s hs (TextII.oneOf z s)
```

演習25.1(2)-A：1 は2の元を証明できました。

## 7. 演習25.1(2)-B：1 は2の部分集合

演習25.1(2)-B：1 は2の部分集合。仮定と証明目標を確認しましょう。

```lean
example {U : Type*} (E : U → U → Prop) (z : U) (s : U → U) (hs : TextII.SuccMapSpec E s) : TextII.ObjectSubset E (TextII.oneOf z s) (TextII.twoOf z s) := by
  intro x hx
  exact TextII.memSuccOfMem E s hs (TextII.oneOf z s) x hx
```

所属は1自身が2の元であること、包含は1の各元が2の元であることです。両者を区別しましょう。

## 8. 帰納的集合は1と2を含む

ここからは対象同士の所属 E と通常の Lean の部分集合への所属を区別します。I は Set U です。

```lean
example {U : Type*} (z : U) (s : U → U) (I : Set U) (hI : TextII.IsInductiveSet z s I) : s z ∈ I ∧ s (s z) ∈ I := by
  have h0 : z ∈ I := hI.1
  have h1 : s z ∈ I := hI.2 z h0
  have h2 : s (s z) ∈ I := hI.2 (s z) h1
  exact ⟨h1, h2⟩
```

帰納的集合は1と2を含むを証明できました。

## 9. 3 は0、1、2のどれでもない

0、1、2 は3に属します。3 がそのいずれかなら自己所属が生じます。正則性公理の帰結を仮定します。

```lean
example {U : Type*} (E : U → U → Prop) (z : U) (s : U → U) (hz : TextII.EmptySpec E z) (hs : TextII.SuccMapSpec E s) (hNo : ∀ x : U, ¬ E x x) : TextII.threeOf z s ∉ ({z, TextII.oneOf z s, TextII.twoOf z s} : Set U) := by
  intro h
  rw [Set.mem_insert_iff, Set.mem_insert_iff, Set.mem_singleton_iff] at h
  apply hNo (TextII.threeOf z s)
  apply (TextII.memThree E z s hz hs (TextII.threeOf z s)).mpr
  rcases h with h0 | h1 | h2
  exact Or.inl (Or.inl h0)
  exact Or.inl (Or.inr h1)
  exact Or.inr h2
```

3 は0、1、2のどれでもないを証明できました。

## 10. 演習25.1(3)：0、1、2だけの集合は帰納的でない

演習25.1(3)：0、1、2だけの集合は帰納的でない。仮定と証明目標を確認しましょう。

```lean
example {U : Type*} (E : U → U → Prop) (z : U) (s : U → U) (hz : TextII.EmptySpec E z) (hs : TextII.SuccMapSpec E s) (hNo : ∀ x : U, ¬ E x x) : ¬ TextII.IsInductiveSet z s ({z, TextII.oneOf z s, TextII.twoOf z s} : Set U) := by
  intro hI
  have h2 : TextII.twoOf z s ∈ ({z, TextII.oneOf z s, TextII.twoOf z s} : Set U) := Set.mem_insert_iff.mpr (Or.inr (Set.mem_insert_iff.mpr (Or.inr (Set.mem_singleton_iff.mpr rfl))))
  have h3 : TextII.threeOf z s ∈ ({z, TextII.oneOf z s, TextII.twoOf z s} : Set U) := hI.2 (TextII.twoOf z s) h2
  exact TextII.threeNotMember E z s hz hs hNo h3
```

演習25.1(3)：0、1、2だけの集合は帰納的でないを証明できました。

## 11. 出発点 I 自身も候補に含まれる

出発点 I 自身も候補に含まれる。仮定と証明目標を確認しましょう。

```lean
example {U : Type*} (z : U) (s : U → U) (I : Set U) (hI : TextII.IsInductiveSet z s I) : I ∈ TextII.inductiveSubsets z s I := by
  constructor
  intro x hx
  exact hx
  exact hI
```

出発点 I 自身も候補に含まれるを証明できました。

## 12. 共通部分 ω への所属条件

ω は I の帰納的部分集合全体の共通部分です。I が帰納的なら候補は非空です。

```lean
example {U : Type*} (z : U) (s : U → U) (I : Set U) (x : U) : x ∈ TextII.omegaOf z s I ↔ ∀ J : Set U, J ⊆ I → TextII.IsInductiveSet z s J → x ∈ J := by
  constructor
  intro hx J hJI hJ
  exact Set.mem_sInter.mp hx J ⟨hJI, hJ⟩
  intro hx
  apply Set.mem_sInter.mpr
  intro J hJ
  exact hx J hJ.1 hJ.2
```

共通部分 ω への所属条件を証明できました。

## 13. ω は0を含む

ω は0を含む。仮定と証明目標を確認しましょう。

```lean
example {U : Type*} (z : U) (s : U → U) (I : Set U) : z ∈ TextII.omegaOf z s I := by
  apply (TextII.memOmega z s I z).mpr
  intro J hJI hJ
  exact hJ.1
```

ω は0を含むを証明できました。

## 14. ω は後者について閉じている

ω は後者について閉じている。仮定と証明目標を確認しましょう。

```lean
example {U : Type*} (z : U) (s : U → U) (I : Set U) (x : U) (hx : x ∈ TextII.omegaOf z s I) : s x ∈ TextII.omegaOf z s I := by
  apply (TextII.memOmega z s I (s x)).mpr
  intro J hJI hJ
  have hxJ : x ∈ J := (TextII.memOmega z s I x).mp hx J hJI hJ
  exact hJ.2 x hxJ
```

ω は後者について閉じているを証明できました。

## 15. ω 自身は帰納的集合

ω 自身は帰納的集合。仮定と証明目標を確認しましょう。

```lean
example {U : Type*} (z : U) (s : U → U) (I : Set U) : TextII.IsInductiveSet z s (TextII.omegaOf z s I) := by
  constructor
  exact TextII.omegaZero z s I
  intro x hx
  exact TextII.omegaSucc z s I x hx
```

ω 自身は帰納的集合を証明できました。

## 16. ω は出発点 I の部分集合

ω は出発点 I の部分集合。仮定と証明目標を確認しましょう。

```lean
example {U : Type*} (z : U) (s : U → U) (I : Set U) (hI : TextII.IsInductiveSet z s I) : TextII.omegaOf z s I ⊆ I := by
  intro x hx
  exact Set.mem_sInter.mp hx I (TextII.inductiveCandidate z s I hI)
```

ω は出発点 I の部分集合を証明できました。

## 17. 帰納的集合の共通部分も帰納的

帰納的集合の共通部分も帰納的。仮定と証明目標を確認しましょう。

```lean
example {U : Type*} (z : U) (s : U → U) (I K : Set U) (hI : TextII.IsInductiveSet z s I) (hK : TextII.IsInductiveSet z s K) : TextII.IsInductiveSet z s (I ∩ K) := by
  constructor
  exact ⟨hI.1, hK.1⟩
  intro x hx
  change x ∈ I ∧ x ∈ K at hx
  exact ⟨hI.2 x hx.1, hK.2 x hx.2⟩
```

帰納的集合の共通部分も帰納的を証明できました。

## 18. 共通部分は左側の集合の部分集合

共通部分は左側の集合の部分集合。仮定と証明目標を確認しましょう。

```lean
example {U : Type*} (I K : Set U) : I ∩ K ⊆ I := by
  intro x hx
  exact hx.1
```

共通部分は左側の集合の部分集合を証明できました。

## 19. ω は任意の帰納的集合の部分集合

K は I の部分集合とは限りません。I と K の共通部分を候補として用いることが核心です。

```lean
example {U : Type*} (z : U) (s : U → U) (I K : Set U) (hI : TextII.IsInductiveSet z s I) (hK : TextII.IsInductiveSet z s K) : TextII.omegaOf z s I ⊆ K := by
  intro x hx
  have hSub : I ∩ K ⊆ I := TextII.natInterSubset I K
  have hInd : TextII.IsInductiveSet z s (I ∩ K) := TextII.interInductive z s I K hI hK
  have h : x ∈ I ∩ K := (TextII.memOmega z s I x).mp hx (I ∩ K) hSub hInd
  exact h.2
```

ω は任意の帰納的集合の部分集合を証明できました。

## 20. ω は最初の帰納的集合の選び方に依存しない

ω は最初の帰納的集合の選び方に依存しない。仮定と証明目標を確認しましょう。

```lean
example {U : Type*} (z : U) (s : U → U) (I K : Set U) (hI : TextII.IsInductiveSet z s I) (hK : TextII.IsInductiveSet z s K) : TextII.omegaOf z s I = TextII.omegaOf z s K := by
  apply Set.Subset.antisymm
  exact TextII.omegaSubsetAny z s I (TextII.omegaOf z s K) hI (TextII.omegaInductive z s K)
  exact TextII.omegaSubsetAny z s K (TextII.omegaOf z s I) hK (TextII.omegaInductive z s I)
```

ω は最初の帰納的集合の選び方に依存しないを証明できました。

## 21. 最小性から集合の形の数学的帰納法

ここでは Lean の自然数の帰納法を使いません。最小の帰納的集合という性質から帰納原理そのものを導きます。

```lean
example {U : Type*} (z : U) (s : U → U) (I : Set U) (A : Set U) (hI : TextII.IsInductiveSet z s I) (hSub : A ⊆ TextII.omegaOf z s I) (hA : TextII.IsInductiveSet z s A) : A = TextII.omegaOf z s I := by
  apply Set.Subset.antisymm
  exact hSub
  exact TextII.omegaSubsetAny z s I A hI hA
```

最小性から集合の形の数学的帰納法を証明できました。

## 22. 性質 P を満たす ω の元を集める

性質 P を満たす ω の元を集める。仮定と証明目標を確認しましょう。

```lean
example {U : Type*} (z : U) (s : U → U) (I : Set U) (P : U → Prop) : TextII.omegaPredicate z s I P ⊆ TextII.omegaOf z s I := by
  intro n hn
  exact hn.1
```

性質 P を満たす ω の元を集めるを証明できました。

## 23. 基底段階と帰納段階から帰納的集合を作る

基底段階と帰納段階から帰納的集合を作る。仮定と証明目標を確認しましょう。

```lean
example {U : Type*} (z : U) (s : U → U) (I : Set U) (P : U → Prop) (h0 : P z) (hStep : ∀ n ∈ TextII.omegaOf z s I, P n → P (s n)) : TextII.IsInductiveSet z s (TextII.omegaPredicate z s I P) := by
  constructor
  exact ⟨TextII.omegaZero z s I, h0⟩
  intro n hn
  exact ⟨TextII.omegaSucc z s I n hn.1, hStep n hn.1 hn.2⟩
```

基底段階と帰納段階から帰納的集合を作るを証明できました。

## 24. 数学的帰納法を最小性から導く

分出に対応する部分集合を作り、その帰納性を証明して ω の最小性を利用します。

```lean
example {U : Type*} (z : U) (s : U → U) (I : Set U) (hI : TextII.IsInductiveSet z s I) (P : U → Prop) (h0 : P z) (hStep : ∀ n ∈ TextII.omegaOf z s I, P n → P (s n)) : ∀ n ∈ TextII.omegaOf z s I, P n := by
  have heq : TextII.omegaPredicate z s I P = TextII.omegaOf z s I := TextII.omegaInductionSet z s I (TextII.omegaPredicate z s I P) hI (TextII.omegaPredicateSubset z s I P) (TextII.omegaPredicateInductive z s I P h0 hStep)
  intro n hn
  rw [← heq] at hn
  exact hn.2
```

数学的帰納法を最小性から導くを証明できました。

## 25. 演習25.1(4)準備：0 の元はすべて ω に属する

演習25.1(4)準備：0 の元はすべて ω に属する。仮定と証明目標を確認しましょう。

```lean
example {U : Type*} (E : U → U → Prop) (z : U) (s : U → U) (I : Set U) (hz : TextII.EmptySpec E z) : ∀ x : U, E x z → x ∈ TextII.omegaOf z s I := by
  intro x hx
  exact False.elim (hz x hx)
```

演習25.1(4)準備：0 の元はすべて ω に属するを証明できました。

## 26. 演習25.1(4)準備：後者の元も ω に属する

演習25.1(4)準備：後者の元も ω に属する。仮定と証明目標を確認しましょう。

```lean
example {U : Type*} (E : U → U → Prop) (z : U) (s : U → U) (I : Set U) (hs : TextII.SuccMapSpec E s) (n : U) (hn : n ∈ TextII.omegaOf z s I) (ih : ∀ x : U, E x n → x ∈ TextII.omegaOf z s I) : ∀ x : U, E x (s n) → x ∈ TextII.omegaOf z s I := by
  intro x hx
  rcases (hs n x).mp hx with hm | heq
  exact ih x hm
  rw [heq]
  exact hn
```

演習25.1(4)準備：後者の元も ω に属するを証明できました。

## 27. 演習25.1(4)：自然数の元は自然数

通常の Nat に対する induction ではなく、先ほど最小性から導いた帰納原理を使います。

```lean
example {U : Type*} (E : U → U → Prop) (z : U) (s : U → U) (I : Set U) (hI : TextII.IsInductiveSet z s I) (hz : TextII.EmptySpec E z) (hs : TextII.SuccMapSpec E s) : ∀ n ∈ TextII.omegaOf z s I, ∀ x : U, E x n → x ∈ TextII.omegaOf z s I := by
  apply TextII.omegaInduction z s I hI (fun n => ∀ x : U, E x n → x ∈ TextII.omegaOf z s I)
  exact TextII.omegaMembersBase E z s I hz
  exact TextII.omegaMembersStep E z s I hs
```

演習25.1(4)：自然数の元は自然数を証明できました。

## 28. 1からの帰納法：0を追加しても ω の部分集合

1からの帰納法：0を追加しても ω の部分集合。仮定と証明目標を確認しましょう。

```lean
example {U : Type*} (z : U) (s : U → U) (I : Set U) (A : Set U) (hSub : A ⊆ TextII.positivePart z s I) : TextII.adjoinZero z A ⊆ TextII.omegaOf z s I := by
  intro x hx
  rcases hx with ha | heq
  exact (hSub ha).1
  rw [heq]
  exact TextII.omegaZero z s I
```

1からの帰納法：0を追加しても ω の部分集合を証明できました。

## 29. 1からの帰納法：0を追加した集合は帰納的

1からの帰納法：0を追加した集合は帰納的。仮定と証明目標を確認しましょう。

```lean
example {U : Type*} (z : U) (s : U → U) (A : Set U) (h1 : s z ∈ A) (hStep : ∀ n ∈ A, s n ∈ A) : TextII.IsInductiveSet z s (TextII.adjoinZero z A) := by
  constructor
  exact Or.inr rfl
  intro n hn
  rcases hn with ha | heq
  exact Or.inl (hStep n ha)
  rw [heq]
  exact Or.inl h1
```

1からの帰納法：0を追加した集合は帰納的を証明できました。

## 30. 演習25.1(5)：1から始まる数学的帰納法

A に0を加えた集合が ω であることを示し、0を除いて A と正の部分の一致を証明します。

```lean
example {U : Type*} (z : U) (s : U → U) (I : Set U) (hI : TextII.IsInductiveSet z s I) (A : Set U) (hSub : A ⊆ TextII.positivePart z s I) (h1 : s z ∈ A) (hStep : ∀ n ∈ A, s n ∈ A) : A = TextII.positivePart z s I := by
  have heq : TextII.adjoinZero z A = TextII.omegaOf z s I := TextII.omegaInductionSet z s I (TextII.adjoinZero z A) hI (TextII.adjoinZeroSubset z s I A hSub) (TextII.adjoinZeroInductive z s A h1 hStep)
  apply Set.Subset.antisymm
  exact hSub
  intro x hx
  have hxO : x ∈ TextII.omegaOf z s I := hx.1
  rw [← heq] at hxO
  rcases hxO with ha | hz
  exact ha
  exact False.elim (hx.2 hz)
```

演習25.1(5)：1から始まる数学的帰納法を証明できました。

## 31. 教材用モデル：0には元がない

natMem は既存の自然数の大小関係です。自然数を集合論から構成したモデルそのものではありません。

```lean
example : TextII.EmptySpec TextII.natMem 0 := by
  intro x hx
  change x < 0 at hx
  omega
```

教材用モデル：0には元がないを証明できました。

## 32. 教材用モデル：後者の所属条件

教材用モデル：後者の所属条件。仮定と証明目標を確認しましょう。

```lean
example : TextII.SuccMapSpec TextII.natMem Nat.succ := by
  intro x y
  change y < Nat.succ x ↔ y < x ∨ y = x
  omega
```

教材用モデル：後者の所属条件を証明できました。

## 33. Peanoの性質：後者は0にならない

Peanoの性質：後者は0にならない。仮定と証明目標を確認しましょう。

```lean
example {U : Type*} (E : U → U → Prop) (z : U) (s : U → U) (hz : TextII.EmptySpec E z) (hs : TextII.SuccMapSpec E s) (x : U) : s x ≠ z := by
  intro h
  have hx : E x (s x) := TextII.selfMemSucc E s hs x
  rw [h] at hx
  exact hz x hx
```

Peanoの性質：後者は0にならないを証明できました。

## 34. 後者が等しく元が異なるなら所属が成立する

後者が等しく元が異なるなら所属が成立する。仮定と証明目標を確認しましょう。

```lean
example {U : Type*} (E : U → U → Prop) (s : U → U) (hs : TextII.SuccMapSpec E s) (x y : U) (h : s x = s y) (hne : x ≠ y) : E x y := by
  have hx : E x (s x) := TextII.selfMemSucc E s hs x
  rw [h] at hx
  rcases (hs y x).mp hx with hm | heq
  exact hm
  exact False.elim (hne heq)
```

後者が等しく元が異なるなら所属が成立するを証明できました。

## 35. Peanoの性質：後者写像は単射

第17回の succInjective は Nat.succ の単射性でした。今回は抽象的な後者の単射性なので setSuccInjective と名付けます。

```lean
example {U : Type*} (E : U → U → Prop) (s : U → U) (hs : TextII.SuccMapSpec E s) (hCycle : ∀ x y : U, ¬ (E x y ∧ E y x)) : Function.Injective s := by
  intro x y h
  classical
  by_contra hn
  have hxy : E x y := TextII.succEqualMem E s hs x y h hn
  have hyx : E y x := TextII.succEqualMem E s hs y x h.symm (fun heq => hn heq.symm)
  exact hCycle x y ⟨hxy, hyx⟩
```

Peanoの性質：後者写像は単射を証明できました。

## 36. 正則性公理から後者の単射性を得る

正則性公理から後者の単射性を得る。仮定と証明目標を確認しましょう。

```lean
example {U : Type*} (E : U → U → Prop) (s : U → U) (hs : TextII.SuccMapSpec E s) (hPair : TextII.PairAxiom E) (hFound : TextII.FoundationAxiom E) : Function.Injective s := by
  apply TextII.setSuccInjective E s hs
  intro x y
  exact TextII.noTwoCycle E hPair hFound x y
```

正則性公理から後者の単射性を得るを証明できました。

## 37. 通常の自然数：後者は0にならない

通常の自然数：後者は0にならない。仮定と証明目標を確認しましょう。

```lean
example (n : ℕ) : Nat.succ n ≠ 0 := by
  exact TextII.succNotZero TextII.natMem 0 Nat.succ TextII.natEmpty TextII.natSuccessor n
```

通常の自然数：後者は0にならないを証明できました。

## 38. 通常の自然数：後者の等号から元の等号

通常の自然数：後者の等号から元の等号。仮定と証明目標を確認しましょう。

```lean
example (m n : ℕ) (h : Nat.succ m = Nat.succ n) : m = n := by
  exact TextII.succInjective h
```

通常の自然数：後者の等号から元の等号を証明できました。

## 39. 再帰による加法：0を加える

addRec は第二引数について再帰します。0では最初の数を返し、後者では一つ小さい第二引数の結果に Nat.succ を適用します。

```lean
example (n : ℕ) : TextII.addRec n 0 = n := by
  rfl
```

再帰による加法：0を加えるを証明できました。

## 40. 再帰による加法：後者を加える

再帰による加法：後者を加える。仮定と証明目標を確認しましょう。

```lean
example (n k : ℕ) : TextII.addRec n (Nat.succ k) = Nat.succ (TextII.addRec n k) := by
  rfl
```

再帰による加法：後者を加えるを証明できました。

## 41. 演習25.1(6)：再帰規則だけで2+2=4

norm_num や omega に頼らず、加法の再帰規則を順に使って計算します。

```lean
example : TextII.addRec 2 2 = 4 := by
  change TextII.addRec 2 (Nat.succ (Nat.succ 0)) = 4
  rw [TextII.addRecSucc, TextII.addRecSucc, TextII.addRecZero]
```

演習25.1(6)：再帰規則だけで2+2=4を証明できました。

## 42. 自作の加法と通常の加法：基底段階

自作の加法と通常の加法：基底段階。仮定と証明目標を確認しましょう。

```lean
example (n : ℕ) : TextII.addRec n 0 = n + 0 := by
  rw [TextII.addRecZero, Nat.add_zero]
```

自作の加法と通常の加法：基底段階を証明できました。

## 43. 自作の加法と通常の加法：帰納段階

自作の加法と通常の加法：帰納段階。仮定と証明目標を確認しましょう。

```lean
example (n k : ℕ) (ih : TextII.addRec n k = n + k) : TextII.addRec n (Nat.succ k) = n + Nat.succ k := by
  rw [TextII.addRecSucc, Nat.add_succ, ih]
```

自作の加法と通常の加法：帰納段階を証明できました。

## 44. 総仕上げ：自作の加法は通常の加法と一致する

再帰は関数の定義、数学的帰納法は命題の証明です。二つの加法の一致を帰納法で示します。

```lean
example (n k : ℕ) : TextII.addRec n k = n + k := by
  exact Nat.rec (motive := fun j => TextII.addRec n j = n + j) (TextII.addRecEqZero n) (TextII.addRecEqStep n) k
```

総仕上げ：自作の加法は通常の加法と一致するを証明できました。

