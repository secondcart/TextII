import Game.Topics.Relations

/-! 通常の Lean で試す補助教材。calc はゲームの Typewriter では使用しない。 -/

example {α : Type*} : TextII.RelSymm (fun a b : α => a = b) := by
  intro a b hab
  exact hab.symm

example {α : Type*} : TextII.RelTrans (fun a b : α => a = b) := by
  intro a b c hab hbc
  calc
    a = b := hab
    _ = c := hbc

example : TextII.RelTrans TextII.dvdRel := by
  intro a b c hab hbc
  rcases hab with ⟨k, hk⟩
  rcases hbc with ⟨l, hl⟩
  refine ⟨k * l, ?_⟩
  calc
    c = b * l := hl
    _ = (a * k) * l := by rw [hk]
    _ = a * (k * l) := by ring

-- 型クラスで同じ性質を表す。最初に constructor でクラスのフィールドを取り出す。
example : Std.Refl (fun a b : ℕ => a ≤ b) := by
  constructor
  intro a
  exact le_refl a

example : Std.Symm (fun a b : ℤ => a = b) := by
  constructor
  intro a b hab
  exact hab.symm

example : IsTrans ℕ (fun a b : ℕ => a ≤ b) := by
  constructor
  intro a b c hab hbc
  exact le_trans hab hbc

/-! ## 第15問の紙の課題
三つの元に制限した ≤ の順序対を、全候補との同値で確認します。
次に部分型の元を使って、四つの性質をその集合上で判定します。 -/

example (a b : ℕ) :
    (a ∈ TextII.smallSet ∧ b ∈ TextII.smallSet ∧ TextII.leRel a b) ↔
      (a, b) ∈ ({(1, 1), (1, 2), (1, 3), (2, 2), (2, 3), (3, 3)} : Set (ℕ × ℕ)) := by
  simp [TextII.smallSet, TextII.leRel]
  omega

namespace World10Supplement

def smallLe (a b : TextII.smallSet) : Prop := a.val ≤ b.val

example : TextII.RelRefl smallLe := by
  intro a
  exact le_refl a.val

example : ¬ TextII.RelSymm smallLe := by
  intro h
  have hrev := h ⟨1, by simp [TextII.smallSet]⟩ ⟨2, by simp [TextII.smallSet]⟩ (Nat.le_succ 1)
  change (2 : ℕ) ≤ 1 at hrev
  norm_num at hrev

example : TextII.RelAntisymm smallLe := by
  intro a b hab hba
  apply Subtype.ext
  exact le_antisymm hab hba

example : TextII.RelTrans smallLe := by
  intro a b c hab hbc
  exact le_trans hab hbc

/-! ## 自分で反例を選ぶ
第20問では一方向だけ成り立つ組、第21問では両方向に成り立つ組を探します。
ここでは模範解答とは別の数を使います。自分で選んだ組でも試してみてください。 -/

example : ¬ TextII.RelSymm TextII.dvdRel := by
  intro h
  have hdiv : TextII.dvdRel 4 12 := ⟨3, rfl⟩
  have hrev := h 4 12 hdiv
  rcases hrev with ⟨k, hk⟩
  omega

example : ¬ TextII.RelAntisymm TextII.dvdRel := by
  intro h
  have hf : TextII.dvdRel 3 (-3) := ⟨-1, rfl⟩
  have hb : TextII.dvdRel (-3) 3 := ⟨-1, rfl⟩
  have heq := h 3 (-3) hf hb
  norm_num at heq

/-! ## 第21問の紙の課題
割り切られる数が正なら、整数の約数はその数以下です。
両方向に適用すると、第14問と同じ形の二つの不等式が得られます。 -/

example (a b : ℤ) (ha : 0 < a) (hb : 0 < b)
    (hab : TextII.dvdRel a b) (hba : TextII.dvdRel b a) : a = b := by
  have hab' : a ≤ b := Int.le_of_dvd hb hab
  have hba' : b ≤ a := Int.le_of_dvd ha hba
  exact le_antisymm hab' hba'

/-! ## 第28問の紙の課題
等号、空関係、整数の整除で、二種類の性質の違いを確認します。 -/

example {α : Type*} :
    TextII.RelSymm (fun a b : α => a = b) ∧ TextII.RelAntisymm (fun a b : α => a = b) := by
  constructor
  · intro a b hab
    exact hab.symm
  · intro a b hab _
    exact hab

def emptyRel (_ _ : ℤ) : Prop := False

example : TextII.RelSymm emptyRel ∧ TextII.RelAntisymm emptyRel ∧ ¬ TextII.RelRefl emptyRel := by
  refine ⟨?_, ?_, ?_⟩
  · intro a b hab
    exact False.elim hab
  · intro a b hab _
    exact False.elim hab
  · intro h
    exact h 0

-- 第18〜21問で得た四つの定理で、整数の整除に対応する表の一行を証明します。
example : TextII.RelRefl TextII.dvdRel ∧ ¬ TextII.RelSymm TextII.dvdRel ∧
    ¬ TextII.RelAntisymm TextII.dvdRel ∧ TextII.RelTrans TextII.dvdRel := by
  exact ⟨TextII.dvdRelRefl, TextII.dvdRelNotSymm, TextII.dvdRelNotAntisymm, TextII.dvdRelTrans⟩

end World10Supplement

/-! ## 証明の方針と Lean の公理依存
第1問では、排中律で場合分けする必要はありません。同じ大小比較でも、
証明に使ったライブラリの補題によって、Lean が報告する依存先は変わります。
下の二つの出力を比べてみてください。 -/

namespace World10Supplement

theorem lessWithNormNum : ((1, 2) : ℕ × ℕ) ∈ TextII.lessPairs := by
  change (1 : ℕ) < 2
  norm_num

theorem lessWithSucc : ((1, 2) : ℕ × ℕ) ∈ TextII.lessPairs := by
  change (1 : ℕ) < 2
  exact Nat.lt_succ_self 1

#print axioms lessWithNormNum
#print axioms lessWithSucc

end World10Supplement
