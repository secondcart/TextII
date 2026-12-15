import Game.Topics.StructureIsomorphisms

open Set

World "StructureIsomorphisms"
Level 9
Title "等号だけの関係は半順序"

Introduction "等号だけの関係は半順序。定義と既習の定理を一つずつ使いましょう。"

/-- 等号だけの関係は半順序。 -/
Statement : TextII.RelRefl TextII.eqOrder ∧ TextII.RelAntisymm TextII.eqOrder ∧ TextII.RelTrans TextII.eqOrder := by
  Hint "反射性・反対称性・推移性を示します。"
  refine ⟨?_, ?_, ?_⟩
  Hint "任意の元を取ります。"
  intro x
  Hint "等号の反射性です。"
  rfl
  Hint "反対称性の仮定を取ります。"
  intro x y hxy hyx
  Hint "第一の関係が既に等号です。"
  exact hxy
  Hint "推移性の仮定を取ります。"
  intro x y z hxy hyz
  Hint "等号の推移性です。"
  exact Eq.trans hxy hyz

NewDefinition TextII.eqOrder
NewTheorem TextII.shiftOrderIsoApply

Conclusion "この問題をクリアしました。次の問題へ進みましょう。"
