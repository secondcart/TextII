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
  rw [← hst] at ht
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
  have hv := congrArg Subtype.val h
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
  simp [TextII.binaryCode] at h
  exact ⟨rfl, by omega⟩
  simp [TextII.binaryCode] at h
  omega
  simp [TextII.binaryCode] at h
  omega
  simp [TextII.binaryCode] at h
  exact ⟨rfl, by omega⟩

theorem listInduction {α : Type*} {P : List α → Prop} (hn : P [])
    (hs : ∀ b l, P l → P (b :: l)) : ∀ l, P l := List.rec hn hs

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
  unfold Function.Injective
  apply TextII.listInduction
  exact TextII.binaryCodeNil
  exact TextII.binaryCodeStep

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
  apply hmem
  exact hself.mpr hmem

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

theorem negNotMonotone : ¬ Monotone TextII.negEquiv := by
  intro h
  have h01 : (0 : ℤ) ≤ 1 := by norm_num
  have he := h h01
  change -(0 : ℤ) ≤ -1 at he
  norm_num at he

end TextII

/--
`TextII.parityValue n false = 2 * n - 1`

もう一つの式は `TextII.parityValue n true = 2 * n` です。`n : ℕ` が正のとき、`false` には奇数、`true` には偶数を割り当てます。`cases b` で使う式が決まります。
-/
DefinitionDoc TextII.parityValue as "TextII.parityValue"

/--
`TextII.parityMap p = ⟨TextII.parityValue p.1.val p.2, TextII.parityValuePos p.1.val p.1.property p.2⟩`

`p : TextII.PosNat × Bool` の番号を正の自然数として返します。`(TextII.parityMap p).val` で番号を、`.property` で正である証明を取り出せます。
-/
DefinitionDoc TextII.parityMap as "TextII.parityMap"

/--
`TextII.BinaryWords = (Σ n : ℕ, Fin n → Bool)`

`⟨n, w⟩` は長さ `n` と各位置のビット `w : Fin n → Bool` をまとめたものです。`n = 0` のときも、空の列が一つあります。
-/
DefinitionDoc TextII.BinaryWords as "TextII.BinaryWords"

/--
`TextII.binaryCode [] = 0`

`TextII.binaryCode (false :: l) = 2 * TextII.binaryCode l + 1`、`TextII.binaryCode (true :: l) = 2 * TextII.binaryCode l + 2` です。計算は末尾から進み、復号では正の符号の偶奇から先頭を読みます。
-/
DefinitionDoc TextII.binaryCode as "TextII.binaryCode"

/--
`TextII.negEquiv n = -n`

`TextII.negEquiv : ℤ ≃ ℤ` の逆写像も符号反転です。`TextII.negEquiv.symm` が逆写像を、`TextII.negEquiv.injective` が単射性を与えます。
-/
DefinitionDoc TextII.negEquiv as "TextII.negEquiv"

/--
`TextII.negAddEquiv n = -n`

`TextII.negAddEquiv : ℤ ≃+ ℤ` は符号反転に加法を保つ証明を付けたものです。`TextII.negAddEquiv.map_add m n` で和の像を書き換えられます。
-/
DefinitionDoc TextII.negAddEquiv as "TextII.negAddEquiv"

/--
`TextII.reviewInterDiff A B C : A ∩ (B \ C) = (A ∩ B) \ C`

`rw [TextII.reviewInterDiff A B C]` で、共通部分を取ってから `C` を除く形にまとめられます。
-/
TheoremDoc TextII.reviewInterDiff as "TextII.reviewInterDiff"

/--
`TextII.reviewRealNoMaximum : ∀ x : ℝ, ∃ y : ℝ, x < y`

`rcases TextII.reviewRealNoMaximum x with ⟨y, hy⟩` で実数 `y` と `hy : x < y` を得ます。
-/
TheoremDoc TextII.reviewRealNoMaximum as "TextII.reviewRealNoMaximum"

/--
`TextII.reviewSmallerPositive : ∀ ε : ℝ, 0 < ε → ∃ y : ℝ, 0 < y ∧ y < ε`

`hε : 0 < ε` があれば、`TextII.reviewSmallerPositive ε hε` から二つの不等式を同時に満たす実数を取り出せます。
-/
TheoremDoc TextII.reviewSmallerPositive as "TextII.reviewSmallerPositive"

/--
`TextII.reviewRationalSquareLogical : (¬ ∃ x : ℚ, x ^ 2 = 2) ↔ (∀ x : ℚ, x ^ 2 ≠ 2)`

`.mp` で解の不存在から各候補を排除し、`.mpr` で各候補の排除から不存在を導きます。この同値だけでは両辺の真偽は決まりません。
-/
TheoremDoc TextII.reviewRationalSquareLogical as "TextII.reviewRationalSquareLogical"

/--
`TextII.reviewImageInterOfInj f hf S T : f '' (S ∩ T) = f '' S ∩ f '' T`

`hf : Function.Injective f` が必要です。`rw [TextII.reviewImageInterOfInj f hf S T]` で共通部分の像を二つの像の共通部分に直せます。
-/
TheoremDoc TextII.reviewImageInterOfInj as "TextII.reviewImageInterOfInj"

/--
`TextII.injOfImageInter f : (∀ S T, f '' (S ∩ T) = f '' S ∩ f '' T) → Function.Injective f`

すべての `S, T` に対する等式 `h` と `hab : f a = f b` があれば、`TextII.injOfImageInter f h hab` で `a = b` を得ます。
-/
TheoremDoc TextII.injOfImageInter as "TextII.injOfImageInter"

/--
`TextII.imageInterIffInjective f : (∀ S T, f '' (S ∩ T) = f '' S ∩ f '' T) ↔ Function.Injective f`

`.mp` は集合の等式から単射性を求める向きです。`(TextII.imageInterIffInjective f).mpr hf S T` では任意の二集合に等式を使えます。
-/
TheoremDoc TextII.imageInterIffInjective as "TextII.imageInterIffInjective"

/--
`TextII.reviewImagePreimageSubset f T : f '' (f ⁻¹' T) ⊆ T`

`hy : y ∈ f '' (f ⁻¹' T)` なら `TextII.reviewImagePreimageSubset f T hy` で `y ∈ T` が得られます。全射性は不要です。
-/
TheoremDoc TextII.reviewImagePreimageSubset as "TextII.reviewImagePreimageSubset"

/--
`TextII.reviewImagePreimageOfSurj f hf T : f '' (f ⁻¹' T) = T`

`hf : Function.Surjective f` があるとき、`rw [TextII.reviewImagePreimageOfSurj f hf T]` で逆像の像を `T` に戻せます。
-/
TheoremDoc TextII.reviewImagePreimageOfSurj as "TextII.reviewImagePreimageOfSurj"

/--
`TextII.surjOfImagePreimage f : (∀ T, f '' (f ⁻¹' T) = T) → Function.Surjective f`

すべての終域の部分集合について等式 `h` があれば、`TextII.surjOfImagePreimage f h y` が `f x = y` を満たす入力の存在を与えます。
-/
TheoremDoc TextII.surjOfImagePreimage as "TextII.surjOfImagePreimage"

/--
`TextII.imagePreimageIffSurjective f : (∀ T, f '' (f ⁻¹' T) = T) ↔ Function.Surjective f`

`.mp` は全射性を導く向きです。`(TextII.imagePreimageIffSurjective f).mpr hf T` で全射のもとでの往復を計算できます。
-/
TheoremDoc TextII.imagePreimageIffSurjective as "TextII.imagePreimageIffSurjective"

/--
`TextII.reviewClassEqIff r hr a b : TextII.eqClass r a = TextII.eqClass r b ↔ r a b`

`hr : Equivalence r` のもとで `.mp` は類の等号から代表元の関係を、`.mpr` は代表元の関係から類の等号を導きます。
-/
TheoremDoc TextII.reviewClassEqIff as "TextII.reviewClassEqIff"

/--
`TextII.parityValuePos n hn b : 0 < TextII.parityValue n b`

`hn : 0 < n` を使います。`⟨TextII.parityValue n b, TextII.parityValuePos n hn b⟩` で `TextII.PosNat` の元が作れます。
-/
TheoremDoc TextII.parityValuePos as "TextII.parityValuePos"

/--
`TextII.parityMapValues n : (TextII.parityMap (n, false)).val = 2 * n.val - 1 ∧ (TextII.parityMap (n, true)).val = 2 * n.val`

`(TextII.parityMapValues n).1` で奇数の式を、`.2` で偶数の式を取り出して書き換えます。
-/
TheoremDoc TextII.parityMapValues as "TextII.parityMapValues"

/--
`TextII.parityValueInj n m hn hm b c : TextII.parityValue n b = TextII.parityValue m c → n = m ∧ b = c`

`hn : 0 < n` と `hm : 0 < m` を渡します。番号の等号に適用すると `.1` で自然数の一致、`.2` でビットの一致が得られます。
-/
TheoremDoc TextII.parityValueInj as "TextII.parityValueInj"

/--
`TextII.parityInj : Function.Injective TextII.parityMap`

`h : TextII.parityMap p = TextII.parityMap q` に `TextII.parityInj h` を使うと、組全体の等号 `p = q` が得られます。
-/
TheoremDoc TextII.parityInj as "TextII.parityInj"

/--
`TextII.parityEvenPreimage y : y.val % 2 = 0 → ∃ p : TextII.PosNat × Bool, TextII.parityMap p = y`

`y : TextII.PosNat` が偶数なら、`TextII.parityEvenPreimage y h` で `y` を与える入力を取り出せます。第1成分の値は `y.val / 2` です。
-/
TheoremDoc TextII.parityEvenPreimage as "TextII.parityEvenPreimage"

/--
`TextII.parityOddPreimage y : y.val % 2 ≠ 0 → ∃ p : TextII.PosNat × Bool, TextII.parityMap p = y`

`y : TextII.PosNat` が奇数なら、`TextII.parityOddPreimage y h` で原像を得ます。第1成分の値は `(y.val + 1) / 2` です。
-/
TheoremDoc TextII.parityOddPreimage as "TextII.parityOddPreimage"

/--
`TextII.paritySurj : Function.Surjective TextII.parityMap`

`rcases TextII.paritySurj y with ⟨p, hp⟩` で正の自然数 `y` に対応する組とその像の等式を得ます。
-/
TheoremDoc TextII.paritySurj as "TextII.paritySurj"

/--
`TextII.parityBijective : Function.Bijective TextII.parityMap`

`TextII.parityBijective.1` が入力の一意性を、`.2` が任意の正の番号に対する入力の存在を与えます。
-/
TheoremDoc TextII.parityBijective as "TextII.parityBijective"

/--
`TextII.fixedLengthFinite n : Finite (Fin n → Bool)`

`letI := TextII.fixedLengthFinite n` で長さ `n` の列の有限性を利用できます。各位置が二通りなので全部で `2 ^ n` 個です。
-/
TheoremDoc TextII.fixedLengthFinite as "TextII.fixedLengthFinite"

/--
`TextII.binaryWordsCountable : Countable TextII.BinaryWords`

`exact TextII.binaryWordsCountable` で、長さと位置ごとのビットを組にした列全体の可算性を示せます。長さも番号付けの対象です。
-/
TheoremDoc TextII.binaryWordsCountable as "TextII.binaryWordsCountable"

/--
`TextII.binaryCodeExample : TextII.binaryCode [false, true] = 5`

`rw [TextII.binaryCodeExample]` でこの列の符号を置き換えます。末尾の `true` による符号 `2` に、先頭の `false` の規則を適用した値です。
-/
TheoremDoc TextII.binaryCodeExample as "TextII.binaryCodeExample"

/--
`TextII.binaryCodeConsPos b l : 0 < TextII.binaryCode (b :: l)`

`have hp := TextII.binaryCodeConsPos b l` を使えば、先頭がある列と空列の符号が等しい場合を不等式で排除できます。
-/
TheoremDoc TextII.binaryCodeConsPos as "TextII.binaryCodeConsPos"

/--
`TextII.binaryCodeConsEq b c l r : TextII.binaryCode (b :: l) = TextII.binaryCode (c :: r) → b = c ∧ TextII.binaryCode l = TextII.binaryCode r`

`rcases TextII.binaryCodeConsEq b c l r h with ⟨hbc, ht⟩` で先頭を比べ、`ht` を残りの列に対する帰納法の仮定に渡せます。
-/
TheoremDoc TextII.binaryCodeConsEq as "TextII.binaryCodeConsEq"

/--
`TextII.binaryCodeNil : ∀ r : List Bool, TextII.binaryCode [] = TextII.binaryCode r → [] = r`

`TextII.binaryCodeNil r h` で、空列と同じ符号を持つ比較相手 `r` も空列だと分かります。
-/
TheoremDoc TextII.binaryCodeNil as "TextII.binaryCodeNil"

/--
`TextII.binaryCodeStep b l : (∀ r, TextII.binaryCode l = TextII.binaryCode r → l = r) → ∀ r, TextII.binaryCode (b :: l) = TextII.binaryCode r → b :: l = r`

`TextII.binaryCodeStep b l ih` は、`l` について任意の列と比較できるという仮定 `ih` を、先頭を一つ加えた列へ引き継ぎます。
-/
TheoremDoc TextII.binaryCodeStep as "TextII.binaryCodeStep"

/--
`TextII.binaryCodeInj : Function.Injective TextII.binaryCode`

`TextII.binaryCodeInj h` に符号の等号を渡して列の等号を得ます。`TextII.binaryCodeInj.countable` で列全体の可算性も分かります。
-/
TheoremDoc TextII.binaryCodeInj as "TextII.binaryCodeInj"

/--
`TextII.binaryListsCountable : Countable (List Bool)`

`exact TextII.binaryListsCountable` で、自然数への符号化による有限ビット列全体の可算性を使えます。長さに上限を置く必要はありません。
-/
TheoremDoc TextII.binaryListsCountable as "TextII.binaryListsCountable"

/--
`TextII.finiteInfiniteBits : Countable (List Bool) ∧ ¬ Countable TextII.BitSeq`

`TextII.finiteInfiniteBits.1` は有限列全体の可算性、`.2` は無限列全体が可算だと仮定して矛盾を導くときに使います。
-/
TheoremDoc TextII.finiteInfiniteBits as "TextII.finiteInfiniteBits"

/--
`TextII.noPowerBijection α : ¬ Nonempty (α ≃ Set α)`

`e : α ≃ Set α` を得たら `TextII.noPowerBijection α ⟨e⟩` で矛盾します。`α` が空の型でも使えます。
-/
TheoremDoc TextII.noPowerBijection as "TextII.noPowerBijection"

/--
`TextII.russellImpossible E : ¬ ∃ R : U, ∀ x : U, E x R ↔ ¬ E x x`

`E : U → U → Prop` を所属と読むと、`TextII.russellImpossible E ⟨R, hR⟩` は自己所属を反転する条件を満たす対象を排除します。
-/
TheoremDoc TextII.russellImpossible as "TextII.russellImpossible"

/--
`TextII.intAddExercise : TextII.intAdd (TextII.mkInt (1, 4)) (TextII.mkInt (5, 2)) = TextII.mkInt (0, 0)`

`rw [TextII.intAddExercise]` で二つの類の和を零の類に直せます。代表元の成分を足すと `(6, 6)` になります。
-/
TheoremDoc TextII.intAddExercise as "TextII.intAddExercise"

/--
`TextII.intMulExercise : TextII.intMul (TextII.mkInt (2, 3)) (TextII.mkInt (4, 1)) = TextII.mkInt (0, 3)`

`rw [TextII.intMulExercise]` で積を `−3` の類に直せます。積の代表元 `(11, 14)` と `(0, 3)` の交差和が一致します。
-/
TheoremDoc TextII.intMulExercise as "TextII.intMulExercise"

/--
`TextII.negInv n : -(-n) = n`

`rw [TextII.negInv n]` で整数の二重の符号反転を消せます。左右どちらの合成でも元に戻ることを示すのに使います。
-/
TheoremDoc TextII.negInv as "TextII.negInv"

/--
`TextII.negEquivBijective : Function.Bijective TextII.negEquiv`

`TextII.negEquivBijective.1` が符号反転の単射性、`.2` が全射性を与えます。加法や順序を保つかは別に調べます。
-/
TheoremDoc TextII.negEquivBijective as "TextII.negEquivBijective"

/--
`TextII.negPreservesAdd : TextII.PreservesAdd TextII.negEquiv`

`TextII.negPreservesAdd m n` で `TextII.negEquiv (m + n) = TextII.negEquiv m + TextII.negEquiv n` を得ます。
-/
TheoremDoc TextII.negPreservesAdd as "TextII.negPreservesAdd"

/--
`TextII.negAddIso m n : TextII.negAddEquiv (m + n) = TextII.negAddEquiv m + TextII.negAddEquiv n`

`rw [TextII.negAddIso m n]` で和の像を像の和に直します。加法同型の `.map_add` をこの写像に適用した形です。
-/
TheoremDoc TextII.negAddIso as "TextII.negAddIso"

/--
`TextII.negNotMonotone : ¬ Monotone TextII.negEquiv`

`h : Monotone TextII.negEquiv` を仮定したら `TextII.negNotMonotone h` が矛盾を与えます。加法を保つ全単射でも大小は逆転します。
-/
TheoremDoc TextII.negNotMonotone as "TextII.negNotMonotone"

/--
`TextII.listInduction : P [] → (∀ b l, P l → P (b :: l)) → ∀ l, P l`

`P : List α → Prop` について `apply TextII.listInduction` とすると、空列の場合と先頭を加える場合が残ります。比較相手があるときは `P l` にその全称量化を含めます。
-/
TheoremDoc TextII.listInduction as "TextII.listInduction"
