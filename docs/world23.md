# 第23ワールド：ZFCの公理を眺める

第36回・Math215 第II巻 第23章（本文238〜245ページ、演習23.1）に対応。

## 学習方針

E : U → U → Prop は集合論の所属を抽象化した関係です。公理を新たな axiom として追加せず、定義した命題を定理の仮定として受け取ります。分出・置換の定義は高階論理の教材用表現であり、一階の公理図式そのものではありません。

空集合の存在と一意性を区別します。無限公理の今回の定式化には空集合の存在が含まれ、分出を使う経路は別解です。正則性から自己所属、二元循環、値全体の存在を仮定した無限降下の不存在を証明します。有限循環を表す集合の存在は別途必要です。chooseOne は Classical.choice を包んだ関数です。通常の Set α と ZFC の公理を同一視せず、ZFC のモデルの存在や無矛盾性を証明したとは考えません。

演習23.1(1)の説明：分出は既にある集合 A の中から条件を満たす元を取り出す。無制限な内包は対象全体から無条件に集合を形成する。演習23.1(2)：条件を x が B に属する、または属さない、と指定する。演習23.1(3)：対の公理と正則性を使って二元循環を否定する。

## 公理と定理の区別

公理は理論の出発点、定義は条件や用語の意味、定理は公理などから導く結論です。EmptySpec は定義にすぎず、存在は分出または今回の無限公理、一意性は外延性から得ます。対の公理を繰り返すと Kuratowski の順序対を構成できます。対は順序対そのものではありません。

無限公理で得た I は空集合を含み後者操作で閉じていますが、自然数全体そのものとは限りません。任意の有限循環を構成する元を集めた非空の対象 C が存在するとき、各元には C にも属する先行元があるため、第30問の定理が適用できます。有限循環の排除にはこの集合の存在も必要であり、任意の抽象関係に対する無条件の主張ではありません。

## 確認テスト（講座の10問）

1. 公理と定理の違いは何か。
2. 空集合の一意性を保証する公理は何か。
3. 二集合の和の存在を保証する公理の組み合わせは何か。
4. 分出ではどこから元を取り出すか。
5. 置換で各入力に要求される条件は何か。
6. 無限公理はどのような集合の存在を保証するか。
7. 正則性が非空集合について要求することは何か。
8. 自己所属の不存在の証明で何を作ったか。
9. 明示的な選択規則がある場合、選択公理は必要か。
10. 今回の Lean コードが意味することは何か。

解答：1. 公理は出発点、定理はそこから導く主張。2. 外延性。3. 対と和集合。4. 既存の集合。5. 出力の一意存在。6. 空集合を含み後者で閉じた集合。7. A と共通の元を持たない元が少なくとも一つ存在すること。8. 一元集合。9. 規則の正当性を証明できれば不要。10. 抽象的な公理に相当する仮定から定理を導いたものであり、ZFC の無矛盾性の証明ではない。

## 1. 外延性公理を適用する

E は抽象的な所属関係です。Extensional E は外延性を表す命題で、定義しただけで成立するわけではありません。hExt を仮定として受け取ります。

```lean
example {U : Type*} (E : U → U → Prop) (hExt : TextII.Extensional E) (A B : U) (h : ∀ x : U, E x A ↔ E x B) : A = B := by
  exact hExt A B h
```

外延性公理を適用するを証明できました。

## 2. 通常のLeanの集合の外延性

通常の Set α の外延性は Lean 内で証明済みの定理です。抽象的な関係 E の外延性を仮定することとは区別します。

```lean
example {α : Type*} (A B : Set α) (h : ∀ x : α, x ∈ A ↔ x ∈ B) : A = B := by
  apply Set.ext
  exact h
```

通常のLeanの集合の外延性を証明できました。

## 3. 外延性から空集合の一意性

EmptySpec E A は A が元を持たないという定義です。今回は空集合の存在ではなく、二つ存在するなら等しいことを証明します。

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

外延性から空集合の一意性を証明できました。

## 4. 対の公理：二つの元を集める

対の公理が作るのは順序対ではなく、a と b を元として持つ集合です。

```lean
example {U : Type*} (E : U → U → Prop) (hPair : TextII.PairAxiom E) (a b : U) : ∃ C : U, E a C ∧ E b C := by
  rcases hPair a b with ⟨C, hC⟩
  refine ⟨C, ?_⟩
  constructor
  exact (hC a).mpr (Or.inl rfl)
  exact (hC b).mpr (Or.inr rfl)
```

対の公理：二つの元を集めるを証明できました。

## 5. 対の公理から一元集合の存在

対の公理から一元集合の存在。どの仮定が必要かを確認しながら証明しましょう。

```lean
example {U : Type*} (E : U → U → Prop) (hPair : TextII.PairAxiom E) (a : U) : ∃ C : U, ∀ x : U, E x C ↔ x = a := by
  rcases hPair a a with ⟨C, hC⟩
  refine ⟨C, ?_⟩
  intro x
  constructor
  intro hx
  rcases (hC x).mp hx with ha | ha
  exact ha
  exact ha
  intro hx
  exact (hC x).mpr (Or.inl hx)
```

対の公理から一元集合の存在を証明できました。

## 6. 二つの集合の和：所属の順方向

二つの集合の和：所属の順方向。どの仮定が必要かを確認しながら証明しましょう。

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

二つの集合の和：所属の順方向を証明できました。

## 7. 二つの集合の和：所属の逆方向

二つの集合の和：所属の逆方向。どの仮定が必要かを確認しながら証明しましょう。

```lean
example {U : Type*} (E : U → U → Prop) (A B C S x : U) (hC : ∀ z : U, E z C ↔ z = A ∨ z = B) (hS : ∀ z : U, E z S ↔ ∃ D : U, E D C ∧ E z D) (hx : E x A ∨ E x B) : E x S := by
  apply (hS x).mpr
  rcases hx with hxA | hxB
  refine ⟨A, ?_, hxA⟩
  exact (hC A).mpr (Or.inl rfl)
  refine ⟨B, ?_, hxB⟩
  exact (hC B).mpr (Or.inr rfl)
```

二つの集合の和：所属の逆方向を証明できました。

## 8. 対と和集合の公理から二集合の和の存在

和集合公理は集合族に適用します。二集合の和を作るには、対の公理でまず集合族を作る必要があります。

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

対と和集合の公理から二集合の和の存在を証明できました。

## 9. 抽象的な部分集合の反射性

抽象的な部分集合の反射性。どの仮定が必要かを確認しながら証明しましょう。

```lean
example {U : Type*} (E : U → U → Prop) (A : U) : TextII.ObjectSubset E A A := by
  intro x hx
  exact hx
```

抽象的な部分集合の反射性を証明できました。

## 10. 冪集合公理：集合自身は冪集合の元

冪集合公理：集合自身は冪集合の元。どの仮定が必要かを確認しながら証明しましょう。

```lean
example {U : Type*} (E : U → U → Prop) (hPower : TextII.PowerAxiom E) (A : U) : ∃ P : U, (∀ B : U, E B P ↔ TextII.ObjectSubset E B A) ∧ E A P := by
  rcases hPower A with ⟨P, hP⟩
  refine ⟨P, hP, ?_⟩
  apply (hP A).mpr
  exact TextII.objectSubsetRefl E A
```

冪集合公理：集合自身は冪集合の元を証明できました。

## 11. 型付き集合における分出

通常の Set α は述語であるため、部分集合を直接作れます。抽象的な所属関係では分出に相当する存在仮定が必要です。

```lean
example {α : Type*} (A : Set α) (P : α → Prop) : ∃ B : Set α, ∀ x : α, x ∈ B ↔ x ∈ A ∧ P x := by
  refine ⟨TextII.restrictSet A P, ?_⟩
  intro x
  rfl
```

型付き集合における分出を証明できました。

## 12. 分出で作られた対象は出発点の部分集合

分出では出発点 A が不可欠です。SeparationFor は一つの述語に関する高階論理の教材用表現であり、一階の公理図式そのものではありません。

```lean
example {U : Type*} (E : U → U → Prop) (P : U → Prop) (A : U) (hSep : TextII.SeparationFor E P) : ∃ B : U, TextII.ObjectSubset E B A ∧ (∀ x : U, E x B ↔ E x A ∧ P x) := by
  rcases hSep A with ⟨B, hB⟩
  refine ⟨B, ?_, hB⟩
  intro x hx
  exact ((hB x).mp hx).1
```

分出で作られた対象は出発点の部分集合を証明できました。

## 13. 演習23.1(1)：分出と無制限な内包の違い

演習23.1(1)は説明問題です。分出は既存の集合 A の中から条件を満たす元を取り出します。無制限な内包は A を指定しません。

```lean
example {U : Type*} (E : U → U → Prop) (hSep : TextII.SeparationFor E (fun x => ¬ E x x)) (A : U) : ∃ R : U, TextII.ObjectSubset E R A ∧ ¬ E R A := by
  rcases hSep A with ⟨R, hR⟩
  refine ⟨R, ?_⟩
  exact TextII.boundedRussellBoth E A R hR
```

R の存在を否定したのではなく、R が A に属さないことを証明しました。これが分出と無制限な内包の違いです。

## 14. 演習23.1(2)-A：共通部分の存在

共通部分は A の中から B にも属する元を取り出した集合です。B は述語を指定するパラメータです。

```lean
example {U : Type*} (E : U → U → Prop) (A B : U) (hSep : TextII.SeparationFor E (fun x => E x B)) : ∃ C : U, ∀ x : U, E x C ↔ E x A ∧ E x B := by
  exact hSep A
```

演習23.1(2)-A：共通部分の存在を証明できました。

## 15. 演習23.1(2)-B：差集合の存在

演習23.1(2)-B：差集合の存在。どの仮定が必要かを確認しながら証明しましょう。

```lean
example {U : Type*} (E : U → U → Prop) (A B : U) (hSep : TextII.SeparationFor E (fun x => ¬ E x B)) : ∃ C : U, ∀ x : U, E x C ↔ E x A ∧ ¬ E x B := by
  exact hSep A
```

演習23.1(2)-B：差集合の存在を証明できました。

## 16. 分出から空集合の存在

分出から空集合の存在。どの仮定が必要かを確認しながら証明しましょう。

```lean
example {U : Type*} (E : U → U → Prop) (A : U) (hSep : TextII.SeparationFor E (fun x => x ≠ x)) : ∃ e : U, TextII.EmptySpec E e := by
  rcases hSep A with ⟨e, he⟩
  refine ⟨e, ?_⟩
  intro x hx
  have hn : x ≠ x := ((he x).mp hx).2
  exact hn rfl
```

分出から空集合の存在を証明できました。

## 17. 置換の準備：恒等対応の一意存在

置換の準備：恒等対応の一意存在。どの仮定が必要かを確認しながら証明しましょう。

```lean
example {U : Type*} (x : U) : ∃! y : U, y = x := by
  refine ⟨x, rfl, ?_⟩
  intro y hy
  exact hy
```

置換の準備：恒等対応の一意存在を証明できました。

## 18. 置換の準備：各入力で一意に定まる

置換の準備：各入力で一意に定まる。どの仮定が必要かを確認しながら証明しましょう。

```lean
example {U : Type*} (E : U → U → Prop) (A : U) : ∀ x : U, E x A → ∃! y : U, y = x := by
  intro x hx
  exact TextII.identityUnique x
```

置換の準備：各入力で一意に定まるを証明できました。

## 19. 置換公理図式：恒等対応の値全体

置換は入力ごとに一意な出力を集める原理です。異なる入力が同じ出力を取っても構いません。恒等対応は置換の仮定の使い方を学ぶための例です。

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

置換公理図式：恒等対応の値全体を証明できました。

## 20. 通常のLeanでの像の存在

終域の型 β が既にあるため、通常の Lean の像は直接作れます。これは ZFC の置換公理図式そのものを証明したものではありません。

```lean
example {α β : Type*} (A : Set α) (f : α → β) : ∃ B : Set β, ∀ y : β, y ∈ B ↔ ∃ x ∈ A, f x = y := by
  refine ⟨f '' A, ?_⟩
  intro y
  rfl
```

通常のLeanでの像の存在を証明できました。

## 21. 集合論的後者：元の集合自身が属する

集合論的後者：元の集合自身が属する。どの仮定が必要かを確認しながら証明しましょう。

```lean
example {U : Type*} (E : U → U → Prop) (x s : U) (hs : TextII.SuccessorSpec E x s) : E x s := by
  apply (hs x).mpr
  right
  rfl
```

集合論的後者：元の集合自身が属するを証明できました。

## 22. 無限公理から空集合の存在

この定式化の無限公理は空集合の存在を内部に含みます。I が自然数全体そのものだとは主張していません。

```lean
example {U : Type*} (E : U → U → Prop) (hInf : TextII.InfinityAxiom E) : ∃ e : U, TextII.EmptySpec E e := by
  rcases hInf with ⟨I, e, he, heI, hStep⟩
  exact ⟨e, he⟩
```

無限公理から空集合の存在を証明できました。

## 23. 無限公理：後者について閉じていること

無限公理：後者について閉じていること。どの仮定が必要かを確認しながら証明しましょう。

```lean
example {U : Type*} (E : U → U → Prop) (hInf : TextII.InfinityAxiom E) : ∃ I e s : U, TextII.EmptySpec E e ∧ E e I ∧ E s I ∧ TextII.SuccessorSpec E e s := by
  rcases hInf with ⟨I, e, he, heI, hStep⟩
  rcases hStep e heI with ⟨s, hsI, hs⟩
  exact ⟨I, e, s, he, heI, hsI, hs⟩
```

無限公理：後者について閉じていることを証明できました。

## 24. 無限と分出から空集合を得る

この無限公理の表現では分出を使わなくても空集合の存在が得られます。ここでは教科書の別の構成経路を確認します。

```lean
example {U : Type*} (E : U → U → Prop) (hInf : TextII.InfinityAxiom E) (hSep : TextII.SeparationFor E (fun x => x ≠ x)) : ∃ e : U, TextII.EmptySpec E e := by
  rcases hInf with ⟨I, e, he, heI, hStep⟩
  exact TextII.emptyExistsFromSeparation E I hSep
```

無限と分出から空集合を得るを証明できました。

## 25. 補充演習：空集合の一意存在

補充演習：空集合の一意存在。どの仮定が必要かを確認しながら証明しましょう。

```lean
example {U : Type*} (E : U → U → Prop) (hExt : TextII.Extensional E) (hInf : TextII.InfinityAxiom E) (hSep : TextII.SeparationFor E (fun x => x ≠ x)) : ∃! e : U, TextII.EmptySpec E e := by
  rcases TextII.emptyViaInfinitySeparation E hInf hSep with ⟨e, he⟩
  refine ⟨e, he, ?_⟩
  intro b hb
  exact TextII.emptyUnique E hExt b e hb he
```

補充演習：空集合の一意存在を証明できました。

## 26. 正則性公理：共通の元を持たない元

正則性は非空の A のすべての元についてではなく、A と共通の元を持たない元が少なくとも一つ存在するという条件です。

```lean
example {U : Type*} (E : U → U → Prop) (hFound : TextII.FoundationAxiom E) (A : U) (hA : ∃ x : U, E x A) : ∃ x : U, E x A ∧ ∀ y : U, E y x → ¬ E y A := by
  exact hFound A hA
```

正則性公理：共通の元を持たない元を証明できました。

## 27. 対と正則性から自己所属の不存在

Russell の逆理には正則性は不要でした。今回は一般の自己所属の不存在を対と正則性の仮定から証明します。

```lean
example {U : Type*} (E : U → U → Prop) (hPair : TextII.PairAxiom E) (hFound : TextII.FoundationAxiom E) (x : U) : ¬ E x x := by
  intro hxx
  rcases TextII.singletonExists E hPair x with ⟨C, hC⟩
  have hxC : E x C := (hC x).mpr rfl
  rcases hFound C ⟨x, hxC⟩ with ⟨z, hzC, hz⟩
  have hzx : z = x := (hC z).mp hzC
  subst z
  exact hz x hxx hxC
```

対と正則性から自己所属の不存在を証明できました。

## 28. 演習23.1(3)：二つの集合の所属循環は存在しない

正則性を二元集合 C に適用して、どちらの元も C と交わってしまうことから矛盾を導きます。x と y が異なるという仮定は不要です。

```lean
example {U : Type*} (E : U → U → Prop) (hPair : TextII.PairAxiom E) (hFound : TextII.FoundationAxiom E) (x y : U) : ¬ (E x y ∧ E y x) := by
  intro h
  rcases h with ⟨hxy, hyx⟩
  rcases hPair x y with ⟨C, hC⟩
  have hxC : E x C := (hC x).mpr (Or.inl rfl)
  have hyC : E y C := (hC y).mpr (Or.inr rfl)
  rcases hFound C ⟨x, hxC⟩ with ⟨z, hzC, hz⟩
  rcases (hC z).mp hzC with hzx | hzy
  subst z
  exact hz y hyx hyC
  subst z
  exact hz x hxy hxC
```

演習23.1(3)：二つの集合の所属循環は存在しないを証明できました。

## 29. 二元循環を持つ対象の不存在

二元循環を持つ対象の不存在。どの仮定が必要かを確認しながら証明しましょう。

```lean
example {U : Type*} (E : U → U → Prop) (hPair : TextII.PairAxiom E) (hFound : TextII.FoundationAxiom E) : ¬ ∃ x y : U, E x y ∧ E y x := by
  intro h
  rcases h with ⟨x, y, hxy⟩
  exact TextII.noTwoCycle E hPair hFound x y hxy
```

二元循環を持つ対象の不存在を証明できました。

## 30. 正則性：すべての元に内部の先行元があることは不可能

有限の循環を一つの集合にまとめられれば、どの元にもその集合内の先行元が存在します。この一般的な矛盾の形を証明します。

```lean
example {U : Type*} (E : U → U → Prop) (hFound : TextII.FoundationAxiom E) (A : U) (hA : ∃ x : U, E x A) (hPred : ∀ x : U, E x A → ∃ y : U, E y A ∧ E y x) : False := by
  rcases hFound A hA with ⟨x, hxA, hx⟩
  rcases hPred x hxA with ⟨y, hyA, hyx⟩
  exact hx y hyx hyA
```

正則性：すべての元に内部の先行元があることは不可能を証明できました。

## 31. 無限降下：列の値全体の内部に先行元が存在する

無限降下：列の値全体の内部に先行元が存在する。どの仮定が必要かを確認しながら証明しましょう。

```lean
example {U : Type*} (E : U → U → Prop) (s : ℕ → U) (hStep : ∀ n : ℕ, E (s (n + 1)) (s n)) (X : U) (hX : ∀ z : U, E z X ↔ ∃ n : ℕ, z = s n) : ∀ x : U, E x X → ∃ y : U, E y X ∧ E y x := by
  intro x hx
  rcases (hX x).mp hx with ⟨n, hn⟩
  refine ⟨s (n + 1), ?_, ?_⟩
  exact (hX (s (n + 1))).mpr ⟨n + 1, rfl⟩
  rw [hn]
  exact hStep n
```

無限降下：列の値全体の内部に先行元が存在するを証明できました。

## 32. 発展：値全体の存在を仮定した無限降下の排除

抽象的な E では、関数 s を与えただけで値全体が対象 X になるとは限りません。ここでは hRange を別途仮定し、置換から導出したとは主張しません。

```lean
example {U : Type*} (E : U → U → Prop) (hFound : TextII.FoundationAxiom E) (s : ℕ → U) (hStep : ∀ n : ℕ, E (s (n + 1)) (s n)) (hRange : ∃ X : U, ∀ z : U, E z X ↔ ∃ n : ℕ, z = s n) : False := by
  rcases hRange with ⟨X, hX⟩
  have hs0 : E (s 0) X := (hX (s 0)).mpr ⟨0, rfl⟩
  have hp : ∀ x : U, E x X → ∃ y : U, E y X ∧ E y x := TextII.descendingRangePred E s hStep X hX
  exact TextII.foundationNoInternalPred E hFound X ⟨s 0, hs0⟩ hp
```

発展：値全体の存在を仮定した無限降下の排除を証明できました。

## 33. 選択の原理：非空型から定数関数を作る

chooseOne h は Classical.choice h を包んだ学習用の定義です。今回は β から選んだ元をすべての入力に返す定数関数を構成します。この単純な非空性の命題は存在の分解によっても証明できます。次問では添字ごとに異なる型から同時に選びます。

```lean
example {α β : Type*} (h : Nonempty β) : Nonempty (α → β) := by
  refine ⟨?_⟩
  intro a
  exact TextII.chooseOne h
```

選んだ一つの値を返す関数が作れました。新しい公理は宣言していません。

## 34. 選択の原理：非空型の族から同時に選ぶ

添字ごとに型 B i が変わることを許した関数を作ります。chooseOne は Lean 自身の Classical.choice を使用します。ZFC の選択公理を直接証明したわけではありません。

```lean
example {ι : Type*} (B : ι → Type*) (h : ∀ i, Nonempty (B i)) : Nonempty ((i : ι) → B i) := by
  refine ⟨?_⟩
  intro i
  exact TextII.chooseOne (h i)
```

選択の原理：非空型の族から同時に選ぶを証明できました。

## 35. 明示的な規則による選択

明示的な規則による選択。どの仮定が必要かを確認しながら証明しましょう。

```lean
example : ∃ c : ℕ → ℕ, ∀ n, c n = n ∨ c n = n + 1 := by
  refine ⟨fun n => n, ?_⟩
  intro n
  exact Or.inl rfl
```

明示的な規則がある場合、今回の証明に選択の原理は不要です。次章では選択公理の役割をさらに学びます。

