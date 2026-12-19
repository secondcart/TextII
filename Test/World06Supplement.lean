import Game.Topics.Sets

/-! 第6回「集合と要素」の補助教材です。
`lake env lean Test/World06Supplement.lean` で検証できます。
ゲームの模範解答とは別に、定義による展開、型エラーと非所属の違い、
紙の課題の式などを確かめます。
-/

namespace TextII.World06

-- 第5・6問。インベントリに載せた式を確かめます。
example {α : Type*} (x a : α) (S : Set α) :
    x ∈ insert a S ↔ x = a ∨ x ∈ S := Set.mem_insert_iff

example {α : Type*} (a b : α) : a ∈ ({b} : Set α) ↔ a = b :=
  Set.mem_singleton_iff

example (P Q R : Prop) : ((P ∨ Q) ∨ R) ↔ (P ∨ (Q ∨ R)) := or_assoc

example (P : Prop) : (P ∨ P) = P := or_self P

example (A B : Set ℤ) (h : ∀ x, x ∈ A ↔ x ∈ B) : A = B := by
  apply Set.ext
  exact h

example (A B : Set ℤ) (hAB : A ⊆ B) (hBA : B ⊆ A) :
    A = B := Set.Subset.antisymm hAB hBA

-- subst は等号の向きによらず変数を置換します。
example (x a : ℤ) (A : Set ℤ) (h : a = x) (ha : a ∈ A) : x ∈ A := by
  subst x
  exact ha

-- 第12問の紙の課題。先に因数分解し、積が正になる二通りを調べます。
example (x : ℝ) : x ^ 2 < 4 ↔ -2 < x ∧ x < 2 := by
  have hfactor : (2 - x) * (2 + x) = 4 - x ^ 2 := by ring
  constructor
  · intro hx
    have hp : 0 < (2 - x) * (2 + x) := by
      rw [hfactor]
      exact sub_pos.mpr hx
    rcases mul_pos_iff.mp hp with h | h
    · constructor
      · linarith [h.2]
      · exact sub_pos.mp h.1
    · exfalso
      linarith [h.1, h.2]
  · intro h
    have hl : 0 < 2 + x := by linarith [h.1]
    have hr : 0 < 2 - x := sub_pos.mpr h.2
    have hp := mul_pos hr hl
    rw [hfactor] at hp
    exact sub_pos.mp hp

-- 両端は入らず、内点は入ります。
example : (-2 : ℝ) ∉ squareBelowFour := by
  change ¬ ((-2 : ℝ) ^ 2 < 4)
  norm_num

example : (2 : ℝ) ∉ squareBelowFour := by
  change ¬ ((2 : ℝ) ^ 2 < 4)
  norm_num

example : (0 : ℝ) ∈ squareBelowFour := by
  change (0 : ℝ) ^ 2 < 4
  norm_num

-- 第15問。型が合わない式では命題を作れないことを確認します。
example : True := by
  fail_if_success
    let bad : Prop := ({1} : Set ℤ) ∈ ({1, 2} : Set ℤ)
  exact True.intro

-- 型が正しい偽の命題については、否定を証明できます。
example : (3 : ℤ) ∉ ({1, 2} : Set ℤ) := by
  rw [Set.mem_insert_iff, Set.mem_singleton_iff]
  intro h
  rcases h with h1 | h2
  · norm_num at h1
  · norm_num at h2

-- 外側の集合の元が集合であるときは、集合の等号に帰着します。
example : ({1} : Set ℤ) ∈ ({{1}} : Set (Set ℤ)) := by
  rw [Set.mem_singleton_iff]

-- 第16・17問の別解。所属の定義を change でまとめて展開することもできます。
example : Obj.num 1 ∈ mixedC := by
  change Obj.num 1 = Obj.num 1 ∨ Obj.num 1 = Obj.single (Obj.num 1)
  left
  rfl

example : Obj.single (Obj.num 1) ∈ mixedC := by
  change Obj.single (Obj.num 1) = Obj.num 1 ∨
    Obj.single (Obj.num 1) = Obj.single (Obj.num 1)
  right
  rfl

-- 第18問。single 同士の等号の中身を取り出します。
example (x y : Obj) (h : Obj.single x = Obj.single y) : x = y := by
  cases h
  rfl

example : Obj.single (Obj.single (Obj.num 1)) ∉ mixedC := by
  unfold mixedC
  rw [Set.mem_insert_iff, Set.mem_singleton_iff]
  intro h
  rcases h with h1 | h2
  · cases h1
  · have he : Obj.single (Obj.num 1) = Obj.num 1 := Obj.single.inj h2
    cases he

-- 第19問の課題。包含と非所属は同時に成り立ちます。
example :
    ({Obj.single (Obj.num 1)} : Set Obj) ⊆ mixedC ∧
    Obj.single (Obj.single (Obj.num 1)) ∉ mixedC := by
  constructor
  · intro x hx
    rw [Set.mem_singleton_iff] at hx
    subst x
    unfold mixedC
    rw [Set.mem_insert_iff, Set.mem_singleton_iff]
    right
    rfl
  · unfold mixedC
    rw [Set.mem_insert_iff, Set.mem_singleton_iff]
    intro h
    rcases h with h1 | h2
    · cases h1
    · cases h2

-- 第24問の課題。5つの真偽を一つの連言にまとめて型検査します。
example :
    Obj.num 1 ∈ mixedA ∧
    Obj.single (Obj.num 1) ∉ mixedA ∧
    ({Obj.num 1} : Set Obj) ⊆ mixedA ∧
    (∅ : Set Obj) ⊆ mixedA ∧
    Obj.empty ∉ mixedA := by
  refine ⟨?_, ?_, ?_, emptySubset mixedA, ?_⟩
  · unfold mixedA
    rw [Set.mem_insert_iff, Set.mem_singleton_iff]
    left
    rfl
  · unfold mixedA
    rw [Set.mem_insert_iff, Set.mem_singleton_iff]
    intro h
    rcases h with h1 | h2
    · cases h1
    · cases h2
  · intro x hx
    rw [Set.mem_singleton_iff] at hx
    subst x
    unfold mixedA
    rw [Set.mem_insert_iff, Set.mem_singleton_iff]
    left
    rfl
  · unfold mixedA
    rw [Set.mem_insert_iff, Set.mem_singleton_iff]
    intro h
    rcases h with h1 | h2
    · cases h1
    · cases h2

end TextII.World06

-- 第18問。別モジュールを import した後でも single が前置で表示されることを検査します。
-- trace_state は検査のための通常の Lean のタクティクで、ゲームには追加しません。
/--
trace: ⊢ TextII.Obj.single (TextII.Obj.single (TextII.Obj.num 1)) ∉ TextII.mixedC
---
trace: ⊢ ¬(TextII.Obj.single (TextII.Obj.single (TextII.Obj.num 1)) = TextII.Obj.num 1 ∨
      TextII.Obj.single (TextII.Obj.single (TextII.Obj.num 1)) = TextII.Obj.single (TextII.Obj.num 1))
-/
#guard_msgs (whitespace := lax) in
example : TextII.Obj.single (TextII.Obj.single (TextII.Obj.num 1)) ∉ TextII.mixedC := by
  trace_state
  unfold TextII.mixedC
  rw [Set.mem_insert_iff, Set.mem_singleton_iff]
  trace_state
  intro h
  rcases h with h1 | h2
  · cases h1
  · cases h2

-- 後置の記法で入力しても同じ符号です。pp_nodot は表示だけを変更します。
example :
    (TextII.Obj.num 1).single.single =
      TextII.Obj.single (TextII.Obj.single (TextII.Obj.num 1)) := by
  rfl
