import Game.Topics.EquivalenceRelations
import Mathlib.Tactic.LinearCombination

/-! 通常の Lean で試す補助教材。最初の二例では、第5・6問で使う等式の変形を calc で一行ずつ追います。 -/

example (d : ℤ) : TextII.RelSymm (TextII.modRel d) := by
  intro m n hmn
  rcases hmn with ⟨k, hk⟩
  refine ⟨-k, ?_⟩
  calc
    n - m = -(m - n) := by ring
    _ = -(d * k) := by rw [hk]
    _ = d * (-k) := by ring

example (d : ℤ) : TextII.RelTrans (TextII.modRel d) := by
  intro m n p hmn hnp
  rcases hmn with ⟨k, hk⟩
  rcases hnp with ⟨l, hl⟩
  refine ⟨k+l, ?_⟩
  calc
    m - p = (m - n) + (n - p) := by ring
    _ = d * k + d * l := by rw [hk, hl]
    _ = d * (k+l) := by ring

#eval (-5 : ℤ) % 4
#eval (6 : ℤ) % 4

-- 対称性だけでなく反対称性も成り立つ同値関係は等号と一致する。
example {α : Type*} {R : α → α → Prop} (h : Equivalence R)
    (ha : TextII.RelAntisymm R) (a b : α) : R a b ↔ a = b := by
  constructor
  · intro hab
    exact ha a b hab (h.symm hab)
  · intro heq
    subst b
    exact h.refl a

/-! ## 第5・6問の計算を別の方法で確かめる
法 d も倍率 k も変数なので、ここでの等式は omega だけでは閉じません。
ゲームで使う nlinarith の代わりに、仮定の等式をどう組み合わせるかを明記します。
linear_combination はこの補助教材での別解です。 -/

example (d m n k : ℤ) (hk : m - n = d * k) : n - m = d * (-k) := by
  fail_if_success omega
  linear_combination -hk

example (d m n p k l : ℤ) (hk : m - n = d * k) (hl : n - p = d * l) :
    m - p = d * (k + l) := by
  fail_if_success omega
  linear_combination hk + hl

-- 第10回の「差が偶数」と法 2 の合同は、定義を開くと一致します。
example (a b : ℤ) : TextII.evenDiff a b ↔ TextII.modRel 2 a b := by
  rfl

namespace World11Supplement

/-! ## 第3問　法 3 で分ける
二数の差が 3 の倍数であることを、余りの一致に言い換えます。 -/

theorem modThreeIff (a b : ℤ) : TextII.modRel 3 a b ↔ a % 3 = b % 3 := by
  constructor
  · rintro ⟨k, hk⟩
    omega
  · intro h
    refine ⟨a / 3 - b / 3, ?_⟩
    omega

example (x : ℤ) (h0 : 0 ≤ x) (h8 : x ≤ 8) :
    (TextII.modRel 3 x 0 ↔ x ∈ ({0, 3, 6} : Set ℤ)) ∧
    (TextII.modRel 3 x 1 ↔ x ∈ ({1, 4, 7} : Set ℤ)) ∧
    (TextII.modRel 3 x 2 ↔ x ∈ ({2, 5, 8} : Set ℤ)) := by
  simp only [modThreeIff, Set.mem_insert_iff, Set.mem_singleton_iff]
  omega

/-! ## 第16問　台集合を 1 以上 4 以下の自然数に限る
台集合を部分型にしておくと、分割の被覆条件はこの四つの元だけについての主張になります。 -/

abbrev Four := {n : ℕ // 1 ≤ n ∧ n ≤ 4}

def outer : Set Four := {a | a.val = 1 ∨ a.val = 4}
def inner : Set Four := {a | a.val = 2 ∨ a.val = 3}
def family : Set (Set Four) := {outer, inner}

theorem partitionFour : TextII.IsPartition family := by
  refine ⟨?_, ?_, ?_⟩
  · intro S hS
    rw [family, Set.mem_insert_iff, Set.mem_singleton_iff] at hS
    rcases hS with rfl | rfl
    · exact ⟨⟨1, by decide⟩, Or.inl rfl⟩
    · exact ⟨⟨2, by decide⟩, Or.inl rfl⟩
  · intro S hS T hT x hxS hxT
    simp only [family, Set.mem_insert_iff, Set.mem_singleton_iff] at hS hT
    rcases hS with rfl | rfl <;> rcases hT with rfl | rfl
    · rfl
    · simp only [outer, inner, Set.mem_ofPred_eq] at hxS hxT
      omega
    · simp only [outer, inner, Set.mem_ofPred_eq] at hxS hxT
      omega
    · rfl
  · intro x
    have hx := x.property
    have cases4 : x.val = 1 ∨ x.val = 4 ∨ x.val = 2 ∨ x.val = 3 := by omega
    rcases cases4 with h | h | h
    · exact ⟨outer, Or.inl rfl, Or.inl h⟩
    · exact ⟨outer, Or.inl rfl, Or.inr h⟩
    · exact ⟨inner, Or.inr rfl, h⟩

example : Equivalence (TextII.sameBlock family) :=
  TextII.partitionEquiv partitionFour

example (a b : Four) :
    TextII.sameBlock family a b ↔
      (a.val, b.val) ∈ ({(1,1), (1,4), (4,1), (4,4), (2,2), (2,3), (3,2), (3,3)} : Set (ℕ × ℕ)) := by
  have h : TextII.sameBlock family a b ↔
      (a ∈ outer ∧ b ∈ outer) ∨ (a ∈ inner ∧ b ∈ inner) := by
    constructor
    · rintro ⟨S, hS, ha, hb⟩
      rw [family, Set.mem_insert_iff, Set.mem_singleton_iff] at hS
      rcases hS with rfl | rfl
      · exact Or.inl ⟨ha, hb⟩
      · exact Or.inr ⟨ha, hb⟩
    · rintro (⟨ha, hb⟩ | ⟨ha, hb⟩)
      · exact ⟨outer, Or.inl rfl, ha, hb⟩
      · exact ⟨inner, Or.inr rfl, ha, hb⟩
  rw [h]
  simp only [outer, inner, Set.mem_ofPred_eq, Set.mem_insert_iff,
    Set.mem_singleton_iff, TextII.pairEqIff]
  omega

/-! ## 第24・25問　商の元の表示と個数
trace_state の出力で、商の元の等号と代表元の関係を順に読みます。 -/

example : TextII.q3 1 = TextII.q3 4 := by
  unfold TextII.q3
  trace_state
  apply Quotient.sound
  trace_state
  change TextII.modRel 3 1 4
  exact ⟨-1, rfl⟩

-- 商の任意の元について示すため、整数 a から作った元の場合に帰着します。
theorem threeCandidates (q : TextII.ModThree) :
    q = TextII.q3 0 ∨ q = TextII.q3 1 ∨ q = TextII.q3 2 := by
  refine Quotient.inductionOn q ?_
  intro a
  have h : a % 3 = 0 ∨ a % 3 = 1 ∨ a % 3 = 2 := by omega
  rcases h with h | h | h
  · left
    exact Quotient.sound ((modThreeIff a 0).mpr (by omega))
  · right
    left
    exact Quotient.sound ((modThreeIff a 1).mpr (by omega))
  · right
    right
    exact Quotient.sound ((modThreeIff a 2).mpr (by omega))

theorem threeDistinct (r s : ℤ) (hr : 0 ≤ r ∧ r < 3) (hs : 0 ≤ s ∧ s < 3) (hne : r ≠ s) :
    TextII.q3 r ≠ TextII.q3 s := by
  intro h
  have hrel : TextII.modRel 3 r s := Quotient.exact h
  have hrem := (modThreeIff r s).mp hrel
  omega

/-! ## 第30問　範囲を外した場合 -/

example : (0 : ℤ) ≠ 4 ∧ TextII.class4 0 = TextII.class4 4 := by
  constructor
  · norm_num
  · apply (TextII.classEqIff (TextII.modRelEquiv 4) 0 4).mp
    exact ⟨-1, rfl⟩

/-! ## 第32・33問　自然数全体を覆わないブロック族 -/

theorem zeroOutside : ¬ TextII.sameBlock TextII.blocks 0 0 := by
  rw [TextII.blockRelIff]
  simp [TextII.oddBlock, TextII.evenBlock]

example : ¬ TextII.IsPartition TextII.blocks := by
  intro h
  exact zeroOutside (TextII.sameBlockRefl h 0)

end World11Supplement
