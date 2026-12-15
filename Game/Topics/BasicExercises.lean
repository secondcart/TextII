import Game.Topics.StructureIsomorphisms

open Set

namespace TextII
set_option autoImplicit false

theorem reviewInterDiff {α : Type*} (A B C : Set α) : A ∩ (B \ C) = (A ∩ B) \ C := by
  ext x
  constructor
  intro hx
  rcases hx with ⟨ha, hb, hc⟩
  exact ⟨⟨ha, hb⟩, hc⟩
  intro hx
  rcases hx with ⟨⟨ha, hb⟩, hc⟩
  exact ⟨ha, hb, hc⟩

theorem reviewRealNoMaximum : ∀ x : ℝ, ∃ y : ℝ, x < y := by
  intro x
  use x + 1
  linarith

theorem reviewSmallerPositive : ∀ ε : ℝ, 0 < ε → ∃ y : ℝ, 0 < y ∧ y < ε := by
  intro ε hε
  refine ⟨ε / 2, ?_, ?_⟩
  linarith
  linarith

theorem reviewRationalSquareLogical : (¬ ∃ x : ℚ, x ^ 2 = 2) ↔ (∀ x : ℚ, x ^ 2 ≠ 2) := by
  constructor
  intro h x hx
  exact h ⟨x, hx⟩
  intro h he
  rcases he with ⟨x, hx⟩
  exact h x hx

theorem reviewImageInterOfInj {α β : Type*} (f : α → β) (hf : Function.Injective f) (S T : Set α) : f '' (S ∩ T) = f '' S ∩ f '' T := by
  apply Set.Subset.antisymm
  exact TextII.imageInterSubset f S T
  intro y hy
  rcases hy with ⟨⟨s, hs, hsy⟩, ⟨t, ht, hty⟩⟩
  have he : f s = f t := hsy.trans hty.symm
  have hst : s = t := hf he
  subst t
  exact ⟨s, ⟨hs, ht⟩, hsy⟩

theorem injOfImageInter {α β : Type*} (f : α → β) (h : ∀ S T : Set α, f '' (S ∩ T) = f '' S ∩ f '' T) : Function.Injective f := by
  intro a b hab
  have ha : f a ∈ f '' ({a} : Set α) := ⟨a, Set.mem_singleton_iff.mpr rfl, rfl⟩
  have hb : f a ∈ f '' ({b} : Set α) := ⟨b, Set.mem_singleton_iff.mpr rfl, hab.symm⟩
  have hy : f a ∈ f '' ({a} : Set α) ∩ f '' ({b} : Set α) := ⟨ha, hb⟩
  rw [← h ({a} : Set α) ({b} : Set α)] at hy
  rcases hy with ⟨x, hx, _⟩
  have hxa : x = a := Set.mem_singleton_iff.mp hx.1
  have hxb : x = b := Set.mem_singleton_iff.mp hx.2
  exact hxa.symm.trans hxb

theorem imageInterIffInjective {α β : Type*} (f : α → β) : (∀ S T : Set α, f '' (S ∩ T) = f '' S ∩ f '' T) ↔ Function.Injective f := by
  constructor
  exact TextII.injOfImageInter f
  intro hf S T
  exact TextII.reviewImageInterOfInj f hf S T

theorem reviewImagePreimageSubset {α β : Type*} (f : α → β) (T : Set β) : f '' (f ⁻¹' T) ⊆ T := by
  intro y hy
  rcases hy with ⟨x, hx, hxy⟩
  change f x ∈ T at hx
  rw [hxy] at hx
  exact hx

theorem reviewImagePreimageOfSurj {α β : Type*} (f : α → β) (hf : Function.Surjective f) (T : Set β) : f '' (f ⁻¹' T) = T := by
  apply Set.Subset.antisymm
  exact TextII.reviewImagePreimageSubset f T
  intro y hy
  rcases hf y with ⟨x, hxy⟩
  refine ⟨x, ?_, hxy⟩
  change f x ∈ T
  rw [hxy]
  exact hy

theorem surjOfImagePreimage {α β : Type*} (f : α → β) (h : ∀ T : Set β, f '' (f ⁻¹' T) = T) : Function.Surjective f := by
  intro y
  have hy : y ∈ (Set.univ : Set β) := Set.mem_univ y
  rw [← h Set.univ] at hy
  rcases hy with ⟨x, _, hxy⟩
  exact ⟨x, hxy⟩

theorem imagePreimageIffSurjective {α β : Type*} (f : α → β) : (∀ T : Set β, f '' (f ⁻¹' T) = T) ↔ Function.Surjective f := by
  constructor
  exact TextII.surjOfImagePreimage f
  intro hf T
  exact TextII.reviewImagePreimageOfSurj f hf T

theorem reviewClassEqIff {α : Type*} (r : α → α → Prop) (hr : Equivalence r) (a b : α) : TextII.eqClass r a = TextII.eqClass r b ↔ r a b := by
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

def parityValue (n : ℕ) (b : Bool) : ℕ := if b then 2 * n else 2 * n - 1

theorem parityValuePos (n : ℕ) (hn : 0 < n) (b : Bool) : 0 < TextII.parityValue n b := by
  cases b
  change 0 < 2 * n - 1
  omega
  change 0 < 2 * n
  omega

def parityMap (p : PosNat × Bool) : PosNat :=
  ⟨parityValue p.1.val p.2, parityValuePos p.1.val p.1.property p.2⟩

theorem parityMapValues (n : TextII.PosNat) : (TextII.parityMap (n, false)).val = 2 * n.val - 1 ∧ (TextII.parityMap (n, true)).val = 2 * n.val := by
  constructor
  rfl
  rfl

theorem parityValueInj (n m : ℕ) (hn : 0 < n) (hm : 0 < m) (b c : Bool) (h : TextII.parityValue n b = TextII.parityValue m c) : n = m ∧ b = c := by
  cases b <;> cases c
  change 2 * n - 1 = 2 * m - 1 at h
  exact ⟨by omega, rfl⟩
  change 2 * n - 1 = 2 * m at h
  omega
  change 2 * n = 2 * m - 1 at h
  omega
  change 2 * n = 2 * m at h
  exact ⟨by omega, rfl⟩

theorem parityInj : Function.Injective TextII.parityMap := by
  intro p q h
  have hv := congrArg (fun k : TextII.PosNat => k.val) h
  change TextII.parityValue p.1.val p.2 = TextII.parityValue q.1.val q.2 at hv
  have he := TextII.parityValueInj p.1.val q.1.val p.1.property q.1.property p.2 q.2 hv
  exact Prod.ext (Subtype.ext he.1) he.2

theorem parityEvenPreimage (y : TextII.PosNat) (h : y.val % 2 = 0) : ∃ p : TextII.PosNat × Bool, TextII.parityMap p = y := by
  have hy := y.property
  have hp : 0 < y.val / 2 := by omega
  refine ⟨(⟨y.val / 2, hp⟩, true), ?_⟩
  apply Subtype.ext
  change 2 * (y.val / 2) = y.val
  omega

theorem parityOddPreimage (y : TextII.PosNat) (h : y.val % 2 ≠ 0) : ∃ p : TextII.PosNat × Bool, TextII.parityMap p = y := by
  have hy := y.property
  have hp : 0 < (y.val + 1) / 2 := by omega
  refine ⟨(⟨(y.val + 1) / 2, hp⟩, false), ?_⟩
  apply Subtype.ext
  change 2 * ((y.val + 1) / 2) - 1 = y.val
  omega

theorem paritySurj : Function.Surjective TextII.parityMap := by
  intro y
  by_cases h : y.val % 2 = 0
  exact TextII.parityEvenPreimage y h
  exact TextII.parityOddPreimage y h

theorem parityBijective : Function.Bijective TextII.parityMap := by
  exact ⟨TextII.parityInj, TextII.paritySurj⟩

abbrev BinaryWords := Σ n : ℕ, Fin n → Bool

theorem fixedLengthFinite (n : ℕ) : Finite (Fin n → Bool) := by
  infer_instance

theorem binaryWordsCountable : Countable TextII.BinaryWords := by
  infer_instance

def binaryCode : List Bool → ℕ
  | [] => 0
  | b :: l => 2 * binaryCode l + (if b then 2 else 1)

theorem binaryCodeExample : TextII.binaryCode [false, true] = 5 := by
  rfl

theorem binaryCodeConsPos (b : Bool) (l : List Bool) : 0 < TextII.binaryCode (b :: l) := by
  cases b
  change 0 < 2 * TextII.binaryCode l + 1
  omega
  change 0 < 2 * TextII.binaryCode l + 2
  omega

theorem binaryCodeConsEq (b c : Bool) (l r : List Bool) (h : TextII.binaryCode (b :: l) = TextII.binaryCode (c :: r)) : b = c ∧ TextII.binaryCode l = TextII.binaryCode r := by
  cases b <;> cases c
  change 2 * TextII.binaryCode l + 1 = 2 * TextII.binaryCode r + 1 at h
  exact ⟨rfl, by omega⟩
  change 2 * TextII.binaryCode l + 1 = 2 * TextII.binaryCode r + 2 at h
  omega
  change 2 * TextII.binaryCode l + 2 = 2 * TextII.binaryCode r + 1 at h
  omega
  change 2 * TextII.binaryCode l + 2 = 2 * TextII.binaryCode r + 2 at h
  exact ⟨rfl, by omega⟩

theorem binaryCodeNil : ∀ r : List Bool, TextII.binaryCode [] = TextII.binaryCode r → ([] : List Bool) = r := by
  intro r h
  rcases r with _ | ⟨b, r⟩
  rfl
  have hp := TextII.binaryCodeConsPos b r
  change 0 = TextII.binaryCode (b :: r) at h
  omega

theorem binaryCodeStep (b : Bool) (l : List Bool) (ih : ∀ r : List Bool, TextII.binaryCode l = TextII.binaryCode r → l = r) : ∀ r : List Bool, TextII.binaryCode (b :: l) = TextII.binaryCode r → b :: l = r := by
  intro r h
  rcases r with _ | ⟨c, r⟩
  have hp := TextII.binaryCodeConsPos b l
  change TextII.binaryCode (b :: l) = 0 at h
  omega
  rcases TextII.binaryCodeConsEq b c l r h with ⟨hbc, ht⟩
  have hl := ih r ht
  rw [hbc, hl]

theorem binaryCodeInj : Function.Injective TextII.binaryCode := by
  intro l r h
  exact List.rec (motive := fun l => ∀ r : List Bool, TextII.binaryCode l = TextII.binaryCode r → l = r) TextII.binaryCodeNil TextII.binaryCodeStep l r h

theorem binaryListsCountable : Countable (List Bool) := by
  exact TextII.binaryCodeInj.countable

theorem finiteInfiniteBits : Countable (List Bool) ∧ ¬ Countable TextII.BitSeq := by
  constructor
  exact TextII.binaryListsCountable
  exact TextII.bitSeqNotCountable

theorem noPowerBijection (α : Type*) : ¬ Nonempty (α ≃ Set α) := by
  intro h
  rcases h with ⟨e⟩
  exact TextII.cantorNoSurj e e.surjective

theorem russellImpossible {U : Type*} (E : U → U → Prop) : ¬ ∃ R : U, ∀ x : U, E x R ↔ ¬ E x x := by
  intro h
  rcases h with ⟨R, hR⟩
  have hself : E R R ↔ ¬ E R R := hR R
  by_cases hmem : E R R
  have hn : ¬ E R R := hself.mp hmem
  exact hn hmem
  have hp : E R R := hself.mpr hmem
  exact hmem hp

theorem intAddExercise : TextII.intAdd (TextII.mkInt (1, 4)) (TextII.mkInt (5, 2)) = TextII.mkInt (0, 0) := by
  change TextII.mkInt (6, 6) = TextII.mkInt (0, 0)
  apply Quotient.sound
  change 6 + 0 = 6 + 0
  norm_num

theorem intMulExercise : TextII.intMul (TextII.mkInt (2, 3)) (TextII.mkInt (4, 1)) = TextII.mkInt (0, 3) := by
  change TextII.mkInt (11, 14) = TextII.mkInt (0, 3)
  apply Quotient.sound
  change 11 + 3 = 14 + 0
  norm_num

theorem negInv (n : ℤ) : -(-n) = n := by
  ring

def negEquiv : ℤ ≃ ℤ where
  toFun := fun n => -n
  invFun := fun n => -n
  left_inv := negInv
  right_inv := negInv

theorem negEquivBijective : Function.Bijective TextII.negEquiv := by
  constructor
  exact TextII.negEquiv.injective
  exact TextII.negEquiv.surjective

theorem negPreservesAdd : TextII.PreservesAdd TextII.negEquiv := by
  intro m n
  change -(m + n) = -m + -n
  ring

def negAddEquiv : ℤ ≃+ ℤ where
  toEquiv := negEquiv
  map_add' := negPreservesAdd

theorem negAddIso (m n : ℤ) : TextII.negAddEquiv (m + n) = TextII.negAddEquiv m + TextII.negAddEquiv n := by
  exact TextII.negAddEquiv.map_add m n

theorem negNotMonotone : ¬ Monotone (fun n : ℤ => -n) := by
  intro h
  have h01 : (0 : ℤ) ≤ 1 := by norm_num
  have he := h h01
  change -(0 : ℤ) ≤ -1 at he
  norm_num at he

end TextII

/-- 正の自然数とビットを奇数・偶数に振り分ける値。 -/
DefinitionDoc TextII.parityValue as "TextII.parityValue"
/-- 正の自然数と二元集合の直積から正の自然数への写像。 -/
DefinitionDoc TextII.parityMap as "TextII.parityMap"
/-- 長さとその長さの有限0–1列を組にした依存和型。 -/
DefinitionDoc TextII.BinaryWords as "TextII.BinaryWords"
/-- 有限0–1列の再帰的な自然数への符号化。教科書の辞書式列挙とは異なる。 -/
DefinitionDoc TextII.binaryCode as "TextII.binaryCode"
/-- 符号反転による全単射。逆写像も符号反転。 -/
DefinitionDoc TextII.negEquiv as "TextII.negEquiv"
/-- 符号反転による加法同型。 -/
DefinitionDoc TextII.negAddEquiv as "TextII.negAddEquiv"
/-- 演習28.1：集合演算と要素追跡。 -/
TheoremDoc TextII.reviewInterDiff as "TextII.reviewInterDiff"
/-- 演習28.2(1)：実数には最大元がない。 -/
TheoremDoc TextII.reviewRealNoMaximum as "TextII.reviewRealNoMaximum"
/-- 演習28.2(2)：より小さい正の実数の存在。 -/
TheoremDoc TextII.reviewSmallerPositive as "TextII.reviewSmallerPositive"
/-- 演習28.2(3)：有理数解の不存在の二つの表現。 -/
TheoremDoc TextII.reviewRationalSquareLogical as "TextII.reviewRationalSquareLogical"
/-- 演習28.3-A：単射なら像の共通部分の等式が成立。 -/
TheoremDoc TextII.reviewImageInterOfInj as "TextII.reviewImageInterOfInj"
/-- 演習28.3-B：像の等式から単射性。 -/
TheoremDoc TextII.injOfImageInter as "TextII.injOfImageInter"
/-- 演習28.3-C：像の共通部分と単射性の必要十分条件。 -/
TheoremDoc TextII.imageInterIffInjective as "TextII.imageInterIffInjective"
/-- 演習28.4-A：像と逆像の包含。 -/
TheoremDoc TextII.reviewImagePreimageSubset as "TextII.reviewImagePreimageSubset"
/-- 演習28.4-B：全射なら等式が成立。 -/
TheoremDoc TextII.reviewImagePreimageOfSurj as "TextII.reviewImagePreimageOfSurj"
/-- 演習28.4-C：像と逆像の等式から全射性。 -/
TheoremDoc TextII.surjOfImagePreimage as "TextII.surjOfImagePreimage"
/-- 演習28.4-D：像と逆像の等式と全射性の必要十分条件。 -/
TheoremDoc TextII.imagePreimageIffSurjective as "TextII.imagePreimageIffSurjective"
/-- 演習28.5：同値類の等号と同値関係。 -/
TheoremDoc TextII.reviewClassEqIff as "TextII.reviewClassEqIff"
/-- 演習28.6-A：番号が正である。 -/
TheoremDoc TextII.parityValuePos as "TextII.parityValuePos"
/-- 奇数と偶数への振り分け。 -/
TheoremDoc TextII.parityMapValues as "TextII.parityMapValues"
/-- 演習28.6-B：番号から元の自然数とビットが決まる。 -/
TheoremDoc TextII.parityValueInj as "TextII.parityValueInj"
/-- 演習28.6-C：単射性。 -/
TheoremDoc TextII.parityInj as "TextII.parityInj"
/-- 偶数の原像を構成する。 -/
TheoremDoc TextII.parityEvenPreimage as "TextII.parityEvenPreimage"
/-- 奇数の原像を構成する。 -/
TheoremDoc TextII.parityOddPreimage as "TextII.parityOddPreimage"
/-- 演習28.6-D：全射性。 -/
TheoremDoc TextII.paritySurj as "TextII.paritySurj"
/-- 演習28.6-E：具体的な全単射。 -/
TheoremDoc TextII.parityBijective as "TextII.parityBijective"
/-- 演習28.7-A：長さを固定すると有限。 -/
TheoremDoc TextII.fixedLengthFinite as "TextII.fixedLengthFinite"
/-- 演習28.7-B：有限0–1列全体は可算。 -/
TheoremDoc TextII.binaryWordsCountable as "TextII.binaryWordsCountable"
/-- 有限列の符号化を計算する。 -/
TheoremDoc TextII.binaryCodeExample as "TextII.binaryCodeExample"
/-- 空でない列の符号は正。 -/
TheoremDoc TextII.binaryCodeConsPos as "TextII.binaryCodeConsPos"
/-- 同じ符号なら先頭と残りの符号が一致。 -/
TheoremDoc TextII.binaryCodeConsEq as "TextII.binaryCodeConsEq"
/-- 有限列の符号化：帰納法の基底段階。 -/
TheoremDoc TextII.binaryCodeNil as "TextII.binaryCodeNil"
/-- 有限列の符号化：帰納段階。 -/
TheoremDoc TextII.binaryCodeStep as "TextII.binaryCodeStep"
/-- 有限列の符号化は単射。 -/
TheoremDoc TextII.binaryCodeInj as "TextII.binaryCodeInj"
/-- 演習28.7-C：具体的な符号化による可算性。 -/
TheoremDoc TextII.binaryListsCountable as "TextII.binaryListsCountable"
/-- 有限列全体と無限列全体の違い。 -/
TheoremDoc TextII.finiteInfiniteBits as "TextII.finiteInfiniteBits"
/-- 演習28.8：Cantorの定理と全単射の不存在。 -/
TheoremDoc TextII.noPowerBijection as "TextII.noPowerBijection"
/-- 演習28.9：Russellの逆理を二つの場合に分ける。 -/
TheoremDoc TextII.russellImpossible as "TextII.russellImpossible"
/-- 演習28.10(1)：商型上の整数の加法。 -/
TheoremDoc TextII.intAddExercise as "TextII.intAddExercise"
/-- 演習28.10(2)：商型上の整数の乗法。 -/
TheoremDoc TextII.intMulExercise as "TextII.intMulExercise"
/-- 演習28.11-A：符号の反転は自身が逆写像。 -/
TheoremDoc TextII.negInv as "TextII.negInv"
/-- 演習28.11-B：符号反転は全単射。 -/
TheoremDoc TextII.negEquivBijective as "TextII.negEquivBijective"
/-- 演習28.11-C：符号反転は加法を保つ。 -/
TheoremDoc TextII.negPreservesAdd as "TextII.negPreservesAdd"
/-- 演習28.11-D：符号反転による加法同型。 -/
TheoremDoc TextII.negAddIso as "TextII.negAddIso"
/-- 演習28.11-E：符号反転は通常の順序を保たない。 -/
TheoremDoc TextII.negNotMonotone as "TextII.negNotMonotone"
