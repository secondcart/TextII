import Game.Topics.EquivalenceRelations

World "EquivalenceRelations"
Level 11
Title "命題11.4(2)：同値性と同値類の等号"

Introduction "順方向では a が共通の元となります。逆方向では a が自分の同値類に属することと集合の等号を使います。"

/-- 命題11.4(2)：同値性と同値類の等号。表示された命題を証明してください。 -/
Statement {α : Type*} {R : α → α → Prop} (h : Equivalence R) (a b : α) : R a b ↔ TextII.eqClass R a = TextII.eqClass R b := by
  Hint "二方向を証明します。"
  constructor
  Hint "a と b が同値と仮定します。"
  intro hab
  Hint "前問の定理に帰着します。"
  apply TextII.classEqOfCommon h a b
  Hint "共通の元として a を選びます。"
  refine ⟨a, ?_, ?_⟩
  Hint "a は自身の同値類に属します。"
  exact h.refl a
  Hint "a は b の同値類にも属します。"
  exact hab
  Hint "逆方向では同値類の等号を仮定します。"
  intro heq
  Hint "a 自身の同値類への所属を得ます。"
  have ha : a ∈ TextII.eqClass R a := h.refl a
  Hint "ha の集合を等号で書き換えます。"
  rw [heq] at ha
  Hint "残る所属が R a b の証明です。"
  exact ha

NewTheorem TextII.classEqOfCommon

Conclusion "同値類の等号を関係の証明へ帰着できるようになりました。"
