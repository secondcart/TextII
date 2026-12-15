import Game.Topics.NaiveSetTheory

open Set

World "NaiveSetTheory"
Level 27
Title "補充演習C：Russellの逆理を直接証明する"

Introduction "補充演習C：Russellの逆理を直接証明する。仮定と目標の意味を一つずつ確かめましょう。"

/-- 補充演習C：Russellの逆理を直接証明する。 -/
Statement {U : Type*} (E : U → U → Prop) (R : U) (hR : TextII.RussellSpec E R) : False := by
  Hint "R 自身を全称命題に代入します。"
  have hi : E R R ↔ ¬ E R R := hR R
  Hint "自己所属 hp を仮定すると同値の順方向から否定が得られ、hp と矛盾します。関数として否定の証明を作ります。"
  have hn : ¬ E R R := fun hp => (hi.mp hp) hp
  Hint "同値の逆方向で自己所属が得られます。"
  have hp : E R R := hi.mpr hn
  Hint "自己所属とその否定の矛盾で証明を終えます。"
  exact hn hp

NewTheorem TextII.noUniversalGivenBounded TextII.unrestrictedImpossible TextII.unrestrictedGivesUniversal TextII.boundedRussellNoSelf TextII.boundedRussellMem TextII.restrictSetSubset TextII.russellDirect

Conclusion "論理の矛盾まで一つの証明で示しました。特定の矛盾を避けることと、ZFC全体の無矛盾性を証明することは異なります。次はZFCの公理を眺めます。"
