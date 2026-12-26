import Game.Topics.NaiveSetTheory

/-! # 第22回　素朴な集合論の限界

`lake env lean Test/World22Supplement.lean` で確認できます。
紙の課題の解答を含みます。先に自分で考えたい場合は、各問の結びを読んでください。
-/

namespace TextII.World22Supplement
set_option autoImplicit false

/-! ## 第12問　床屋の規則

`shaves y x` は「`y` が `x` のひげを剃る」と読みます。
ゲームの `E x y` と引数の順序が逆になる点に注意してください。
-/
theorem noVillageBarber {Person : Type*} (shaves : Person → Person → Prop)
    (b : Person) (rule : ∀ x, shaves b x ↔ ¬ shaves x x) : False := by
  have self := rule b
  have hn : ¬ shaves b b := by
    intro hb
    exact (self.mp hb) hb
  exact hn (self.mpr hn)

-- 「剃ってもらう人は自分で剃らない」という片方向だけなら、
-- 一人だけの村で、誰も剃らない規則が条件を満たします。
def shavesNobody (_ _ : Unit) : Prop := False

example : (∀ x, shavesNobody () x → ¬ shavesNobody x x) ∧
    ¬ (∀ x, ¬ shavesNobody x x → shavesNobody () x) := by
  constructor
  · intro x hx
    exact False.elim hx
  · intro h
    have hn : ¬ shavesNobody () () := by
      intro hp
      exact hp
    exact hn (h () hn)

/-! ## 第21問　範囲そのものが結果になる二例

`empty` は ∅、`one` は {∅}、`pair` は {∅, {∅}} の符号です。
三つの対象の間の所属だけを記録しています。
-/
inductive Token where
  | empty
  | one
  | pair

open Token

def belongs : Token → Token → Prop
  | empty, one => True
  | empty, pair => True
  | one, pair => True
  | _, _ => False

theorem pairMembers (x : Token) : belongs x pair ↔ x = empty ∨ x = one := by
  cases x <;> simp [belongs]

theorem pairBounded : TextII.BoundedRussellSpec belongs pair pair := by
  intro x
  have hn : ¬ belongs x x := by
    cases x <;> exact id
  constructor
  · intro hx
    exact ⟨hx, hn⟩
  · intro hx
    exact hx.1

example : TextII.ObjectSubset belongs pair pair ∧ ¬ belongs pair pair :=
  TextII.boundedRussellBoth belongs pair pair pairBounded

-- ゲームの二対象の例では、範囲に入るのは false に対応する ∅ だけです。
example (x : Bool) : TextII.toyMem x true ↔ x = false := by
  constructor
  · intro h
    exact h.1
  · intro h
    exact ⟨h, rfl⟩

example : TextII.ObjectSubset TextII.toyMem true true ∧ ¬ TextII.toyMem true true :=
  TextII.boundedRussellBoth TextII.toyMem true true TextII.toyBounded

-- 第20問を、途中結果を入れ子にして書く方法です。
theorem boundedRussellNotMemNested {U : Type*} (E : U → U → Prop)
    (A R : U) (hR : TextII.BoundedRussellSpec E A R) : ¬ E R A := by
  intro hRA
  have hi : E R R ↔ ¬ E R R := by
    constructor
    · intro hRR
      exact ((hR R).mp hRR).2
    · intro hnRR
      exact (hR R).mpr ⟨hRA, hnRR⟩
  exact TextII.cantorNotIffNot (E R R) hi

/-! ## 第26問　Cantor の表を所属関係と読む

`E x y` を `x ∈ f y` と読みます。もし `f` が全射なら、全体集合を返す行も、
任意の行を Russell の条件で絞った行もあります。第26問を適用できます。
-/
theorem noSurjViaSeparation {α : Type*} (f : α → Set α) :
    ¬ Function.Surjective f := by
  intro hf
  let E : α → α → Prop := fun x y => x ∈ f y
  have hSep : ∀ A, ∃ R, TextII.BoundedRussellSpec E A R := by
    intro A
    rcases hf {x | x ∈ f A ∧ x ∉ f x} with ⟨R, hR⟩
    refine ⟨R, ?_⟩
    intro x
    change x ∈ f R ↔ x ∈ f A ∧ x ∉ f x
    rw [hR]
    rfl
  rcases hf Set.univ with ⟨V, hV⟩
  apply TextII.noUniversalGivenBounded E hSep
  refine ⟨V, ?_⟩
  intro x
  change x ∈ f V
  rw [hV]
  exact Set.mem_univ x

-- 第21回第32問と同じ復号写像で、第26問を経由する別解を得ます。
theorem noInjViaSeparation {α : Type*} (i : Set α → α) :
    ¬ Function.Injective i := by
  intro hi
  exact noSurjViaSeparation (TextII.cantorDecode i) (TextII.cantorDecodeSurj i hi)

/-! ## 第27問　否定を作る部分も直接書く

ゲームで使った `TextII.cantorNegOfIff` の部分を `intro` から書いてみます。
-/
theorem russellDirectNested {U : Type*} (E : U → U → Prop)
    (R : U) (hR : TextII.RussellSpec E R) : False := by
  have hi : E R R ↔ ¬ E R R := hR R
  have hn : ¬ E R R := by
    intro hp
    exact (hi.mp hp) hp
  exact hn (hi.mpr hn)

/-! ## 公理への依存

復号写像の構成と、与えられた全射を使う段階を分けて比較します。
ここで確認するのは各証明が使う公理です。ZFC の無矛盾性の証明にはなりません。
-/
#print axioms TextII.russellSelf
#print axioms TextII.russellContradiction
#print axioms TextII.noRussellObject
#print axioms TextII.unrestrictedImpossible
#print axioms TextII.boundedRussellNoSelf
#print axioms TextII.boundedRussellIff
#print axioms TextII.boundedRussellNotMem
#print axioms TextII.noUniversalGivenBounded
#print axioms TextII.russellDirect
#print axioms noVillageBarber
#print axioms pairBounded
#print axioms boundedRussellNotMemNested
#print axioms noSurjViaSeparation
#print axioms noInjViaSeparation
#print axioms russellDirectNested

end TextII.World22Supplement
