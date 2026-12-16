import Game.Topics.NaiveSetTheory

/-! 第22ワールドの補助教材。ゲーム外で通常のネストした証明を確認する。 -/
namespace TextII.World22Supplement
set_option autoImplicit false

-- 範囲を限定した Russell 集合が出発点の集合に属さないことを示す。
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

-- 補助定理を使わない証明。
theorem russellDirectNested {U : Type*} (E : U → U → Prop)
    (R : U) (hR : TextII.RussellSpec E R) : False := by
  have hi : E R R ↔ ¬ E R R := hR R
  have hn : ¬ E R R := by
    intro hp
    exact (hi.mp hp) hp
  exact hn (hi.mpr hn)

-- 公理依存性を実際の Lean で調べる。ZFC 全体の無矛盾性の検証ではない。
#print axioms TextII.russellContradiction
#print axioms TextII.unrestrictedImpossible
#print axioms TextII.boundedRussellNotMem
#print axioms TextII.noUniversalGivenBounded
#print axioms TextII.russellDirect

end TextII.World22Supplement
