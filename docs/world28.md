# 第28ワールド：基本演習

第41回、Math215 第II巻第28章（本文274〜279ページ）、演習28.1〜28.11。

総合演習です。最初の一手を自分で考え、必要なときだけヒントを使ってください。既習の定義・定理を選ぶ練習です。

演習28.2は量化記号への翻訳問題です。(1) ∀ x : ℝ, ∃ y : ℝ, x < y。(2) ∀ ε : ℝ, 0 < ε → ∃ y : ℝ, 0 < y ∧ y < ε。(3) ¬ ∃ x : ℚ, x ^ 2 = 2、または ∀ x : ℚ, x ^ 2 ≠ 2。第4問は論理的同値性のみを証明し、平方根2の無理性そのものの追加証明は今回は収録していません。

演習28.7の長さ付き有限列は Sigma 型、補足の具体的符号化は List Bool。後者は教科書の辞書式列挙と異なるが、単射であるため可算性が従う。具体的な符号化の全射性は扱わない。通常の induction と generalizing の使い方は補助教材を参照。

第11ワールドの eqClass、第4ワールドの PosNat、第20ワールドの BitSeq、第21ワールドの cantorNoSurj、第26ワールドの MyInt と演算、第27ワールドの PreservesAdd を再利用する。

演習28.10の結果は加法が整数0、乗法が整数−3。代表元の計算結果はそれぞれ (6,6) と (11,14)。

## 1. 演習28.1：集合演算と要素追跡

要素追跡で証明しましょう。集合の等号と連言の組み立て方を思い出してください。まず自分で最初の一手を考えてみましょう。

```lean

example {α : Type*} (A B C : Set α) : A ∩ (B \ C) = (A ∩ B) \ C := by
  ext x
  constructor
  intro hx
  rcases hx with ⟨ha, hb, hc⟩
  exact ⟨⟨ha, hb⟩, hc⟩
  intro hx
  rcases hx with ⟨⟨ha, hb⟩, hc⟩
  exact ⟨ha, hb, hc⟩

```



## 2. 演習28.2(1)：実数には最大元がない

記述式の翻訳は ∀ x : ℝ, ∃ y : ℝ, x < y です。証明は補充演習です。

```lean

example : ∀ x : ℝ, ∃ y : ℝ, x < y := by
  intro x
  use x + 1
  linarith

```



## 3. 演習28.2(2)：より小さい正の実数の存在

存在する実数が正であるという条件も必要です。量化記号への翻訳を確認した後、証明に進みます。

```lean

example : ∀ ε : ℝ, 0 < ε → ∃ y : ℝ, 0 < y ∧ y < ε := by
  intro ε hε
  refine ⟨ε / 2, ?_, ?_⟩
  linarith
  linarith

```



## 4. 演習28.2(3)：有理数解の不存在の二つの表現

ここで証明するのは二つの翻訳の論理的同値性であり、平方根2の無理性そのものではありません。

```lean

example : (¬ ∃ x : ℚ, x ^ 2 = 2) ↔ (∀ x : ℚ, x ^ 2 ≠ 2) := by
  constructor
  intro h x hx
  exact h ⟨x, hx⟩
  intro h he
  rcases he with ⟨x, hx⟩
  exact h x hx

```



## 5. 演習28.3-A：単射なら像の共通部分の等式が成立

第15ワールドの要素追跡を復習します。一方向の包含は単射性なしで成立します。

```lean

example {α β : Type*} (f : α → β) (hf : Function.Injective f) (S T : Set α) : f '' (S ∩ T) = f '' S ∩ f '' T := by
  apply Set.Subset.antisymm
  exact TextII.imageInterSubset f S T
  intro y hy
  rcases hy with ⟨⟨s, hs, hsy⟩, ⟨t, ht, hty⟩⟩
  have he : f s = f t := hsy.trans hty.symm
  have hst : s = t := hf he
  subst t
  exact ⟨s, ⟨hs, ht⟩, hsy⟩

```



## 6. 演習28.3-B：像の等式から単射性

全称命題にどの集合を代入すると元の等号が得られるでしょうか。ここが演習28.3の核心です。

```lean

example {α β : Type*} (f : α → β) (h : ∀ S T : Set α, f '' (S ∩ T) = f '' S ∩ f '' T) : Function.Injective f := by
  intro a b hab
  have ha : f a ∈ f '' ({a} : Set α) := ⟨a, Set.mem_singleton_iff.mpr rfl, rfl⟩
  have hb : f a ∈ f '' ({b} : Set α) := ⟨b, Set.mem_singleton_iff.mpr rfl, hab.symm⟩
  have hy : f a ∈ f '' ({a} : Set α) ∩ f '' ({b} : Set α) := ⟨ha, hb⟩
  rw [← h ({a} : Set α) ({b} : Set α)] at hy
  rcases hy with ⟨x, hx, _⟩
  have hxa : x = a := Set.mem_singleton_iff.mp hx.1
  have hxb : x = b := Set.mem_singleton_iff.mp hx.2
  exact hxa.symm.trans hxb

```



## 7. 演習28.3-C：像の共通部分と単射性の必要十分条件

二方向で何を仮定し何を示すのかを確認します。

```lean

example {α β : Type*} (f : α → β) : (∀ S T : Set α, f '' (S ∩ T) = f '' S ∩ f '' T) ↔ Function.Injective f := by
  constructor
  exact TextII.injOfImageInter f
  intro hf S T
  exact TextII.reviewImageInterOfInj f hf S T

```



## 8. 演習28.4-A：像と逆像の包含

単射性も全射性も不要です。逆像と逆写像を混同しないでください。

```lean

example {α β : Type*} (f : α → β) (T : Set β) : f '' (f ⁻¹' T) ⊆ T := by
  intro y hy
  rcases hy with ⟨x, hx, hxy⟩
  change f x ∈ T at hx
  rw [hxy] at hx
  exact hx

```



## 9. 演習28.4-B：全射なら等式が成立

全射性は逆方向の包含に必要です。

```lean

example {α β : Type*} (f : α → β) (hf : Function.Surjective f) (T : Set β) : f '' (f ⁻¹' T) = T := by
  apply Set.Subset.antisymm
  exact TextII.reviewImagePreimageSubset f T
  intro y hy
  rcases hf y with ⟨x, hxy⟩
  refine ⟨x, ?_, hxy⟩
  change f x ∈ T
  rw [hxy]
  exact hy

```



## 10. 演習28.4-C：像と逆像の等式から全射性

演習28.3では一元集合を使いましたが、全射性には終域全体を選ぶと便利です。

```lean

example {α β : Type*} (f : α → β) (h : ∀ T : Set β, f '' (f ⁻¹' T) = T) : Function.Surjective f := by
  intro y
  have hy : y ∈ (Set.univ : Set β) := Set.mem_univ y
  rw [← h Set.univ] at hy
  rcases hy with ⟨x, _, hxy⟩
  exact ⟨x, hxy⟩

```



## 11. 演習28.4-D：像と逆像の等式と全射性の必要十分条件

必要十分条件をまとめます。

```lean

example {α β : Type*} (f : α → β) : (∀ T : Set β, f '' (f ⁻¹' T) = T) ↔ Function.Surjective f := by
  constructor
  exact TextII.surjOfImagePreimage f
  intro hf T
  exact TextII.reviewImagePreimageOfSurj f hf T

```



## 12. 演習28.5：同値類の等号と同値関係

第11ワールドの eqClass を再利用します。商型の等号ではなく、集合としての同値類の等号です。

```lean

example {α : Type*} (r : α → α → Prop) (hr : Equivalence r) (a b : α) : TextII.eqClass r a = TextII.eqClass r b ↔ r a b := by
  constructor
  intro h
  have ha : a ∈ TextII.eqClass r a := hr.refl a
  rw [h] at ha
  exact ha
  intro hab
  ext x
  change r x a ↔ r x b
  constructor
  intro hxa
  exact hr.trans hxa hab
  intro hxb
  exact hr.trans hxb (hr.symm hab)

```



## 13. 演習28.6-A：番号が正である

教科書の自然数は1から始まります。falseを0、trueを1とみなします。

```lean

example (n : ℕ) (hn : 0 < n) (b : Bool) : 0 < TextII.parityValue n b := by
  cases b
  change 0 < 2 * n - 1
  omega
  change 0 < 2 * n
  omega

```



## 14. 奇数と偶数への振り分け

まず具体的な計算規則を確認します。

```lean

example (n : TextII.PosNat) : (TextII.parityMap (n, false)).val = 2 * n.val - 1 ∧ (TextII.parityMap (n, true)).val = 2 * n.val := by
  constructor
  rfl
  rfl

```



## 15. 演習28.6-B：番号から元の自然数とビットが決まる

単射性の算術的な核心を取り出します。自然数の引き算は切り詰められるので、正値性が重要です。

```lean

example (n m : ℕ) (hn : 0 < n) (hm : 0 < m) (b c : Bool) (h : TextII.parityValue n b = TextII.parityValue m c) : n = m ∧ b = c := by
  cases b <;> cases c
  change 2 * n - 1 = 2 * m - 1 at h
  exact ⟨by omega, rfl⟩
  change 2 * n - 1 = 2 * m at h
  omega
  change 2 * n = 2 * m - 1 at h
  omega
  change 2 * n = 2 * m at h
  exact ⟨by omega, rfl⟩

```



## 16. 演習28.6-C：単射性

congrArg は部分型の値を比較し、Subtype.ext は値の等号から部分型の等号を作ります。

```lean

example : Function.Injective TextII.parityMap := by
  intro p q h
  have hv := congrArg (fun k : TextII.PosNat => k.val) h
  change TextII.parityValue p.1.val p.2 = TextII.parityValue q.1.val q.2 at hv
  have he := TextII.parityValueInj p.1.val q.1.val p.1.property q.1.property p.2 q.2 hv
  exact Prod.ext (Subtype.ext he.1) he.2

```



## 17. 偶数の原像を構成する

終域の正の偶数 y について、原像は (y/2, true) です。

```lean

example (y : TextII.PosNat) (h : y.val % 2 = 0) : ∃ p : TextII.PosNat × Bool, TextII.parityMap p = y := by
  have hy := y.property
  have hp : 0 < y.val / 2 := by omega
  refine ⟨(⟨y.val / 2, hp⟩, true), ?_⟩
  apply Subtype.ext
  change 2 * (y.val / 2) = y.val
  omega

```



## 18. 奇数の原像を構成する

終域の正の奇数 y について、原像は ((y+1)/2, false) です。

```lean

example (y : TextII.PosNat) (h : y.val % 2 ≠ 0) : ∃ p : TextII.PosNat × Bool, TextII.parityMap p = y := by
  have hy := y.property
  have hp : 0 < (y.val + 1) / 2 := by omega
  refine ⟨(⟨(y.val + 1) / 2, hp⟩, false), ?_⟩
  apply Subtype.ext
  change 2 * ((y.val + 1) / 2) - 1 = y.val
  omega

```



## 19. 演習28.6-D：全射性

二つの原像の構成を組み合わせます。

```lean

example : Function.Surjective TextII.parityMap := by
  intro y
  by_cases h : y.val % 2 = 0
  exact TextII.parityEvenPreimage y h
  exact TextII.parityOddPreimage y h

```



## 20. 演習28.6-E：具体的な全単射

これで教科書の奇数・偶数への対応が全単射であることが示せました。

```lean

example : Function.Bijective TextII.parityMap := by
  exact ⟨TextII.parityInj, TextII.paritySurj⟩

```



## 21. 演習28.7-A：長さを固定すると有限

長さ0の列も一つ存在します。各位置には二つの値を選ぶことができます。

```lean

example (n : ℕ) : Finite (Fin n → Bool) := by
  infer_instance

```



## 22. 演習28.7-B：有限0–1列全体は可算

Sigma は長さによって第二成分の型が変化する依存和型です。数学的には可算個の有限集合の非交和です。

```lean

example : Countable TextII.BinaryWords := by
  infer_instance

```



## 23. 有限列の符号化を計算する

List Bool は有限0–1列です。空列は []、先頭を追加する記法は :: です。

```lean

example : TextII.binaryCode [false, true] = 5 := by
  rfl

```



## 24. 空でない列の符号は正

空列だけが符号0になる理由を確認します。

```lean

example (b : Bool) (l : List Bool) : 0 < TextII.binaryCode (b :: l) := by
  cases b
  change 0 < 2 * TextII.binaryCode l + 1
  omega
  change 0 < 2 * TextII.binaryCode l + 2
  omega

```



## 25. 同じ符号なら先頭と残りの符号が一致

先頭が違う場合を排除し、先頭が同じ場合は残りの列の符号に帰着します。

```lean

example (b c : Bool) (l r : List Bool) (h : TextII.binaryCode (b :: l) = TextII.binaryCode (c :: r)) : b = c ∧ TextII.binaryCode l = TextII.binaryCode r := by
  cases b <;> cases c
  change 2 * TextII.binaryCode l + 1 = 2 * TextII.binaryCode r + 1 at h
  exact ⟨rfl, by omega⟩
  change 2 * TextII.binaryCode l + 1 = 2 * TextII.binaryCode r + 2 at h
  omega
  change 2 * TextII.binaryCode l + 2 = 2 * TextII.binaryCode r + 1 at h
  omega
  change 2 * TextII.binaryCode l + 2 = 2 * TextII.binaryCode r + 2 at h
  exact ⟨rfl, by omega⟩

```



## 26. 有限列の符号化：帰納法の基底段階

比較対象を任意にしておくことが帰納法で重要です。

```lean

example : ∀ r : List Bool, TextII.binaryCode [] = TextII.binaryCode r → ([] : List Bool) = r := by
  intro r h
  rcases r with _ | ⟨b, r⟩
  rfl
  have hp := TextII.binaryCodeConsPos b r
  change 0 = TextII.binaryCode (b :: r) at h
  omega

```



## 27. 有限列の符号化：帰納段階

帰納法の仮定は任意の比較対象 r に使える形です。二つの列の残りが一致することを示します。

```lean

example (b : Bool) (l : List Bool) (ih : ∀ r : List Bool, TextII.binaryCode l = TextII.binaryCode r → l = r) : ∀ r : List Bool, TextII.binaryCode (b :: l) = TextII.binaryCode r → b :: l = r := by
  intro r h
  rcases r with _ | ⟨c, r⟩
  have hp := TextII.binaryCodeConsPos b l
  change TextII.binaryCode (b :: l) = 0 at h
  omega
  rcases TextII.binaryCodeConsEq b c l r h with ⟨hbc, ht⟩
  have hl := ih r ht
  rw [hbc, hl]

```



## 28. 有限列の符号化は単射

ゲームでは List.rec で帰納原理を使います。通常の induction を使った別解も補助教材に収録します。

```lean

example : Function.Injective TextII.binaryCode := by
  intro l r h
  exact List.rec (motive := fun l => ∀ r : List Bool, TextII.binaryCode l = TextII.binaryCode r → l = r) TextII.binaryCodeNil TextII.binaryCodeStep l r h

```



## 29. 演習28.7-C：具体的な符号化による可算性

可算性には自然数への単射で十分です。この符号化の全射性までは証明しません。

```lean

example : Countable (List Bool) := by
  exact TextII.binaryCodeInj.countable

```



## 30. 有限列全体と無限列全体の違い

長さに上限がない有限列全体と、一つの列自体が無限に続く無限列全体は異なります。

```lean

example : Countable (List Bool) ∧ ¬ Countable TextII.BitSeq := by
  constructor
  exact TextII.binaryListsCountable
  exact TextII.bitSeqNotCountable

```



## 31. 演習28.8：Cantorの定理と全単射の不存在

第21ワールドのCantorの定理を適切に再利用しましょう。今回は濃度の不等号ではなく等しくないことだけが目標です。

```lean

example (α : Type*) : ¬ Nonempty (α ≃ Set α) := by
  intro h
  rcases h with ⟨e⟩
  exact TextII.cantorNoSurj e e.surjective

```



## 32. 演習28.9：Russellの逆理を二つの場合に分ける

抽象的な所属関係 E を使います。Cantorの定理では全射性を否定し、ここでは対象の存在を否定します。

```lean

example {U : Type*} (E : U → U → Prop) : ¬ ∃ R : U, ∀ x : U, E x R ↔ ¬ E x x := by
  intro h
  rcases h with ⟨R, hR⟩
  have hself : E R R ↔ ¬ E R R := hR R
  by_cases hmem : E R R
  have hn : ¬ E R R := hself.mp hmem
  exact hn hmem
  have hp : E R R := hself.mpr hmem
  exact hmem hp

```



## 33. 演習28.10(1)：商型上の整数の加法

第26ワールドの MyInt と intAdd を再利用します。結果は整数0です。

```lean

example : TextII.intAdd (TextII.mkInt (1, 4)) (TextII.mkInt (5, 2)) = TextII.mkInt (0, 0) := by
  change TextII.mkInt (6, 6) = TextII.mkInt (0, 0)
  apply Quotient.sound
  change 6 + 0 = 6 + 0
  norm_num

```



## 34. 演習28.10(2)：商型上の整数の乗法

代表元は異なっても同値類は一致します。結果は整数−3です。

```lean

example : TextII.intMul (TextII.mkInt (2, 3)) (TextII.mkInt (4, 1)) = TextII.mkInt (0, 3) := by
  change TextII.mkInt (11, 14) = TextII.mkInt (0, 3)
  apply Quotient.sound
  change 11 + 3 = 14 + 0
  norm_num

```



## 35. 演習28.11-A：符号の反転は自身が逆写像

符号反転が全単射であることを示す準備です。

```lean

example (n : ℤ) : -(-n) = n := by
  ring

```



## 36. 演習28.11-B：符号反転は全単射

一つ前の問題の逆写像の性質で構成した Equiv を利用します。

```lean

example : Function.Bijective TextII.negEquiv := by
  constructor
  exact TextII.negEquiv.injective
  exact TextII.negEquiv.surjective

```



## 37. 演習28.11-C：符号反転は加法を保つ

加法を保つことを証明します。逆写像も同じ写像なので加法を保ちます。

```lean

example : TextII.PreservesAdd TextII.negEquiv := by
  intro m n
  change -(m + n) = -m + -n
  ring

```



## 38. 演習28.11-D：符号反転による加法同型

Equiv と加法保存から AddEquiv を構成しました。

```lean

example (m n : ℤ) : TextII.negAddEquiv (m + n) = TextII.negAddEquiv m + TextII.negAddEquiv n := by
  exact TextII.negAddEquiv.map_add m n

```



## 39. 演習28.11-E：符号反転は通常の順序を保たない

特定の加法同型が順序を保たないことを示します。整数が自身と順序同型でないという主張ではありません。

```lean

example : ¬ Monotone (fun n : ℤ => -n) := by
  intro h
  have h01 : (0 : ℤ) ≤ 1 := by norm_num
  have he := h h01
  change -(0 : ℤ) ≤ -1 at he
  norm_num at he

```


