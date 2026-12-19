import Game.Topics.SetOperations
import Mathlib.Data.Set.Lattice.Indexed
import Mathlib.Algebra.Order.Archimedean.Real.Basic

namespace TextII

/-- 実数 t を添字とする一点集合。 -/
def singletonFamily (t : ℝ) : Set ℝ := {t}

/-- 全体集合 U に相対的な和集合。 -/
def relUnion {α ι : Type*} (U : Set α) (A : ι → Set α) : Set α :=
  {x | x ∈ U ∧ ∃ i, x ∈ A i}

/-- 全体集合 U に相対的な共通部分。 -/
def relInter {α ι : Type*} (U : Set α) (A : ι → Set α) : Set α :=
  {x | x ∈ U ∧ ∀ i, x ∈ A i}

/-- 第4回の正の自然数の部分型を、集合族の添字として再利用する。 -/
abbrev PositiveIndex := PosNat

/-- 正の自然数 n に対する実数の半径 1/n。 -/
noncomputable def radius (n : PositiveIndex) : ℝ := 1 / (n.val : ℝ)

noncomputable def centeredOpen (n : PositiveIndex) : Set ℝ := Set.Ioo (-radius n) (radius n)
noncomputable def positiveOpen (n : PositiveIndex) : Set ℝ := Set.Ioo 0 (radius n)
def closedFamily (n : PositiveIndex) : Set ℝ := Set.Icc (-(n.val : ℝ)) (n.val : ℝ)
def rayFamily (n : PositiveIndex) : Set ℝ := Set.Ici (n.val : ℝ)

/-- 正の自然数に関するArchimedes性。 -/
theorem existsPositiveIndexGt (x : ℝ) : ∃ n : TextII.PositiveIndex, x < (n.val : ℝ) := by
  rcases exists_nat_gt x with ⟨k, hk⟩
  have hpos : 0 < k + 1 := Nat.zero_lt_succ k
  refine ⟨⟨k + 1, hpos⟩, ?_⟩
  change x < ((k + 1 : ℕ) : ℝ)
  rw [Nat.cast_succ]
  linarith

/-- 正の添字を実数として扱う。 -/
theorem indexCastPos (n : TextII.PositiveIndex) : 0 < (n.val : ℝ) := by
  exact Nat.cast_pos.mpr n.property

/-- 半径 1/n は正である。 -/
theorem radiusPos (n : TextII.PositiveIndex) : 0 < TextII.radius n := by
  change 0 < 1 / (n.val : ℝ)
  have hn : 0 < (n.val : ℝ) := TextII.indexCastPos n
  apply div_pos
  norm_num
  exact hn

/-- 任意の正の実数より小さい 1/n を選ぶ。 -/
theorem existsRadiusLt (r : ℝ) (hr : 0 < r) : ∃ n : TextII.PositiveIndex, TextII.radius n < r := by
  rcases TextII.existsPositiveIndexGt (1 / r) with ⟨n, hn⟩
  have hnpos : 0 < (n.val : ℝ) := TextII.indexCastPos n
  have hmul : 1 < (n.val : ℝ) * r := (div_lt_iff₀ hr).mp hn
  refine ⟨n, ?_⟩
  change 1 / (n.val : ℝ) < r
  apply (div_lt_iff₀ hnpos).mpr
  rw [mul_comm r (n.val : ℝ)]
  exact hmul

/-- 原点を中心とする開区間の共通部分。 -/
theorem centeredOpenInter : (⋂ n, TextII.centeredOpen n) = ({0} : Set ℝ) := by
  ext x
  rw [Set.mem_iInter, Set.mem_singleton_iff]
  constructor
  intro hall
  by_contra hne
  have hp : 0 < |x| := abs_pos.mpr hne
  rcases TextII.existsRadiusLt |x| hp with ⟨n, hn⟩
  have hx := hall n
  rw [TextII.centeredOpen, Set.mem_Ioo] at hx
  have habs : |x| < TextII.radius n := abs_lt.mpr hx
  linarith
  intro hx
  subst x
  intro n
  rw [TextII.centeredOpen, Set.mem_Ioo]
  have hp := TextII.radiusPos n
  constructor
  linarith
  exact hp

/-- 正の開区間の共通部分は空。 -/
theorem positiveOpenInter : (⋂ n, TextII.positiveOpen n) = (∅ : Set ℝ) := by
  ext x
  rw [Set.mem_iInter]
  constructor
  intro hall
  have h1 := hall ⟨1, Nat.zero_lt_succ 0⟩
  rw [TextII.positiveOpen, Set.mem_Ioo] at h1
  rcases TextII.existsRadiusLt x h1.1 with ⟨n, hn⟩
  have hx := hall n
  change 0 < x ∧ x < TextII.radius n at hx
  linarith [hx.2]
  intro hf
  exact False.elim hf

/-- 無限個のDe Morgan：和集合の補集合。 -/
theorem complIUnion {α ι : Type*} (A : ι → Set α) : (⋃ i, A i)ᶜ = ⋂ i, (A i)ᶜ := by
  ext x
  rw [Set.mem_compl_iff]
  rw [Set.mem_iUnion, Set.mem_iInter]
  constructor
  intro h
  intro i hi
  exact h ⟨i, hi⟩
  intro h hex
  rcases hex with ⟨i, hi⟩
  exact h i hi

/-- 無限個のDe Morgan：共通部分の補集合。 -/
theorem complIInter {α ι : Type*} (A : ι → Set α) : (⋂ i, A i)ᶜ = ⋃ i, (A i)ᶜ := by
  ext x
  rw [Set.mem_compl_iff]
  rw [Set.mem_iInter, Set.mem_iUnion]
  rw [TextII.notAll]
  rfl

/-- 全体集合 U に関する De Morgan：和集合を除く場合。 -/
theorem relativeComplUnion {α ι : Type*} (U : Set α) (A : ι → Set α) : U \ TextII.relUnion U A = TextII.relInter U (fun i => U \ A i) := by
  ext x
  constructor
  intro h
  rcases h with ⟨hu, hn⟩
  refine ⟨hu, ?_⟩
  intro i
  refine ⟨hu, ?_⟩
  intro hi
  exact hn ⟨hu, ⟨i, hi⟩⟩
  intro h
  rcases h with ⟨hu, hall⟩
  refine ⟨hu, ?_⟩
  intro hex
  rcases hex with ⟨_, i, hi⟩
  exact (hall i).2 hi

/-- 全体集合 U に関する De Morgan：共通部分を除く場合。 -/
theorem relativeComplInter {α ι : Type*} (U : Set α) (A : ι → Set α) : U \ TextII.relInter U A = TextII.relUnion U (fun i => U \ A i) := by
  ext x
  constructor
  intro h
  rcases h with ⟨hu, hn⟩
  refine ⟨hu, ?_⟩
  by_contra hne
  apply hn
  refine ⟨hu, ?_⟩
  intro i
  by_contra hi
  exact hne ⟨i, hu, hi⟩
  intro h
  rcases h with ⟨hu, i, _, hi⟩
  refine ⟨hu, ?_⟩
  intro hall
  exact hi (hall.2 i)

end TextII

/--
`TextII.singletonFamily t = {t}`

実数 t に一点集合を対応させる集合族です。`unfold TextII.singletonFamily` で定義を展開できます。添字の型と集合の元の型は一般には異なります。
-/
DefinitionDoc TextII.singletonFamily as "TextII.singletonFamily"
/--
`Set.mem_iUnion : x ∈ (⋃ i, A i) ↔ ∃ i, x ∈ A i`

和集合への所属は、元を含む添字の存在です。`rw [Set.mem_iUnion] at hx` で仮定を存在命題に変換し、`rcases hx with ⟨i, hi⟩` で証人と所属を取り出せます。
-/
TheoremDoc Set.mem_iUnion as "Set.mem_iUnion"
/--
`Set.mem_iInter : x ∈ (⋂ i, A i) ↔ ∀ i, x ∈ A i`

共通部分への所属は、任意の添字での所属です。`rw [Set.mem_iInter] at hx` の後、`exact hx j` で指定した添字 j の所属を証明できます。
-/
TheoremDoc Set.mem_iInter as "Set.mem_iInter"
/--
`[IsEmpty ι]：∀ (i : ι), False`

添字を一つも持たない型であることを表す型クラスです。`[IsEmpty ι]` が仮定にあれば `IsEmpty.false i` で矛盾を得られます。
-/
DefinitionDoc IsEmpty as "IsEmpty"
/--
`IsEmpty.false (i : ι) : False`

`[IsEmpty ι]` のもとで仮に i が ι の元だとすると矛盾します。`exact IsEmpty.false i` で False を示し、任意のゴールには `exact False.elim (IsEmpty.false i)` を使えます。
-/
TheoremDoc IsEmpty.false as "IsEmpty.false"
/--
`TextII.relUnion U A = {x | x ∈ U ∧ ∃ i, x ∈ A i}`

集合 U 内の相対的な和集合です。所属を仮定したとき `rcases hx with ⟨hu, i, hi⟩` で U への所属、添字、個別の所属を取り出せます。
-/
DefinitionDoc TextII.relUnion as "TextII.relUnion"
/--
`TextII.relInter U A = {x | x ∈ U ∧ ∀ i, x ∈ A i}`

集合 U 内の相対的な共通部分です。所属の証明 hx から `hx.1` で U への所属、`hx.2 i` で添字 i の所属を得ます。
-/
DefinitionDoc TextII.relInter as "TextII.relInter"
/--
`exists_nat_gt (x : ℝ) : ∃ n : ℕ, x < (n : ℝ)`

Archimedes 性により実数 x を超える自然数が取れます。`rcases exists_nat_gt x with ⟨n, hn⟩` と使います。n は 0 以上ですが、正であるとは限りません。
-/
TheoremDoc exists_nat_gt as "exists_nat_gt"
/--
`TextII.PositiveIndex = TextII.PosNat = {n : ℕ // 0 < n}`

第4回の正の自然数の部分型の別名です。集合族の添字という役割を明示するために使います。`n.val` は画面では `↑n`、`(n.val : ℝ)` は `↑↑n` と表示されます。内側は正の自然数から自然数へ、外側は自然数から実数への型変換です。例えば `⟨1, Nat.zero_lt_succ 0⟩` で添字 1 を作れます。
-/
DefinitionDoc TextII.PositiveIndex as "TextII.PositiveIndex"
/--
`Nat.cast_succ n : (↑(n.succ) : ℝ) = (n : ℝ) + 1`

自然数の後者の型変換です。`rw [Nat.cast_succ]` で自然数に 1 を加えた後の実数への変換を、実数で 1 を加える形に直せます。実数以外の適切な型でも使えます。
-/
TheoremDoc Nat.cast_succ as "Nat.cast_succ"
/--
`Nat.cast_pos : 0 < (n : ℝ) ↔ 0 < n`

n は自然数です。自然数で正だという証明 h があれば、`exact Nat.cast_pos.mpr h` で実数としての正性を得ます。
-/
TheoremDoc Nat.cast_pos as "Nat.cast_pos"
/--
`TextII.existsPositiveIndexGt x : ∃ n : TextII.PositiveIndex, x < (n.val : ℝ)`

実数 x を超える正の添字が存在します。`rcases TextII.existsPositiveIndexGt x with ⟨n, hn⟩` で値と不等式を取り出せます。
-/
TheoremDoc TextII.existsPositiveIndexGt as "TextII.existsPositiveIndexGt"
/--
`TextII.radius n = 1 / (n.val : ℝ)`

正の添字に対する実数の半径です。`unfold TextII.radius` または `change 0 < 1 / (n.val : ℝ)` で定義に戻せます。半径を小さくするには添字を大きく取ります。
-/
DefinitionDoc TextII.radius as "TextII.radius"
/--
`div_pos (ha : 0 < a) (hb : 0 < b) : 0 < a / b`

実数などで分子と分母がともに正なら商も正です。`exact div_pos ha hb`、または `apply div_pos` で二つの正性を示します。
-/
TheoremDoc div_pos as "div_pos"
/--
`TextII.indexCastPos n : 0 < (n.val : ℝ)`

正の添字 n を実数に変換しても正です。`have hn := TextII.indexCastPos n` で分母を払うための正性を用意できます。
-/
TheoremDoc TextII.indexCastPos as "TextII.indexCastPos"
/--
`div_lt_iff₀ (hc : 0 < c) : a / c < b ↔ a < b * c`

正の分母 c で不等号の向きを変えずに分母を払えます。`(div_lt_iff₀ hc).mp h` は左から右へ、`(div_lt_iff₀ hc).mpr h` は右から左へ変換します。
-/
TheoremDoc div_lt_iff₀ as "div_lt_iff₀"
/--
`mul_comm a b : a * b = b * a`

可換な乗法で積の順序を交換できます。`rw [mul_comm a b]` で指定した積だけを書き換えます。
-/
TheoremDoc mul_comm as "mul_comm"
/--
`TextII.radiusPos n : 0 < TextII.radius n`

どの正の添字でも半径は正です。`have hp := TextII.radiusPos n` で 0 が開区間の内部に入ることなどを示せます。
-/
TheoremDoc TextII.radiusPos as "TextII.radiusPos"
/--
`TextII.centeredOpen n = Set.Ioo (-TextII.radius n) (TextII.radius n)`

原点を中心とする開区間です。`rw [TextII.centeredOpen, Set.mem_Ioo] at hx` で両端との厳密不等式を得ます。
-/
DefinitionDoc TextII.centeredOpen as "TextII.centeredOpen"
/--
`abs_pos : 0 < |x| ↔ x ≠ 0`

絶対値の正性と非零性が同値です。`exact abs_pos.mpr hne` で x ≠ 0 から距離の正性を示します。
-/
TheoremDoc abs_pos as "abs_pos"
/--
`abs_lt : |x| < r ↔ -r < x ∧ x < r`

絶対値の上界は二つの厳密不等式と同値です。`have habs := abs_lt.mpr hx` で両側の不等式から絶対値の上界を得ます。逆は `abs_lt.mp habs` です。
-/
TheoremDoc abs_lt as "abs_lt"
/--
`TextII.existsRadiusLt r (hr : 0 < r) : ∃ n : TextII.PositiveIndex, TextII.radius n < r`

任意の正の実数 r より小さい半径を選べます。`rcases TextII.existsRadiusLt r hr with ⟨n, hn⟩` でその添字と不等式を取り出します。
-/
TheoremDoc TextII.existsRadiusLt as "TextII.existsRadiusLt"
/--
`TextII.positiveOpen n = Set.Ioo 0 (TextII.radius n)`

0 と半径の間の開区間です。`rw [TextII.positiveOpen, Set.mem_Ioo] at hx` で `0 < x ∧ x < TextII.radius n` を得ます。
-/
DefinitionDoc TextII.positiveOpen as "TextII.positiveOpen"
/--
`TextII.centeredOpenInter : (⋂ n, TextII.centeredOpen n) = ({0} : Set ℝ)`

原点を中心とする開区間すべてに共通するのは 0 です。`rw [TextII.centeredOpenInter]` でこの共通部分を一点集合に直せます。順方向の証明では排中律を使います。
-/
TheoremDoc TextII.centeredOpenInter as "TextII.centeredOpenInter"
/--
`TextII.positiveOpenInter : (⋂ n, TextII.positiveOpen n) = (∅ : Set ℝ)`

正の開区間の共通部分は空です。`rw [TextII.positiveOpenInter]` で書き換えられます。共通部分への所属から直接矛盾を導くので排中律は不要です。
-/
TheoremDoc TextII.positiveOpenInter as "TextII.positiveOpenInter"
/--
`TextII.complIUnion A : (⋃ i, A i)ᶜ = ⋂ i, (A i)ᶜ`

和集合の補集合は補集合の共通部分です。`rw [TextII.complIUnion A]` で左から右に書き換えます。排中律は不要です。
-/
TheoremDoc TextII.complIUnion as "TextII.complIUnion"
/--
`TextII.complIInter A : (⋂ i, A i)ᶜ = ⋃ i, (A i)ᶜ`

共通部分の補集合は補集合の和集合です。`rw [TextII.complIInter A]` で書き換えられます。順方向は全称の否定から反例を得るので排中律に依存します。
-/
TheoremDoc TextII.complIInter as "TextII.complIInter"
/--
`TextII.relativeComplUnion U A : U \ TextII.relUnion U A = TextII.relInter U (fun i => U \ A i)`

U の中で和集合を除く法則です。`rw [TextII.relativeComplUnion U A]` と使います。新しい集合族は添字 i に U から A i を除いた集合を対応させます。排中律は不要です。
-/
TheoremDoc TextII.relativeComplUnion as "TextII.relativeComplUnion"
/--
`Set.Icc a b = {x | a ≤ x ∧ x ≤ b}`

閉区間は両端を含みます。`change a ≤ x ∧ x ≤ b` で所属を二つの不等式として示せます。
-/
DefinitionDoc Set.Icc as "Set.Icc"
/--
`TextII.closedFamily n = Set.Icc (-(n.val : ℝ)) (n.val : ℝ)`

正の添字 n に閉区間 [-n,n] を対応させます。所属条件は `-(n.val : ℝ) ≤ x ∧ x ≤ (n.val : ℝ)` です。
-/
DefinitionDoc TextII.closedFamily as "TextII.closedFamily"
/--
`TextII.relativeComplInter U A : U \ TextII.relInter U A = TextII.relUnion U (fun i => U \ A i)`

U の中で共通部分を除く法則です。`rw [TextII.relativeComplInter U A]` と使います。順方向では排中律を使い、逆方向は不要です。
-/
TheoremDoc TextII.relativeComplInter as "TextII.relativeComplInter"
/--
`Set.Ici a = {x | a ≤ x}`

下端を含み、上端を持たない区間です。`change a ≤ x` で所属条件を不等式に直せます。
-/
DefinitionDoc Set.Ici as "Set.Ici"
/--
`TextII.rayFamily n = Set.Ici (n.val : ℝ)`

正の添字 n に半直線 [n,∞) を対応させます。仮定 hx なら `change (n.val : ℝ) ≤ x at hx` で所属条件を取り出せます。
-/
DefinitionDoc TextII.rayFamily as "TextII.rayFamily"
