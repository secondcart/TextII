import Game.Topics.ZFCAxioms

open Set

World "ZFCAxioms"
Level 17
Title "置換の準備：恒等対応の一意存在"

Introduction "置換の準備：恒等対応の一意存在。どの仮定が必要かを確認しながら証明しましょう。"

/-- 置換の準備：恒等対応の一意存在。 -/
Statement {U : Type*} (x : U) : ∃! y : U, y = x := by
  Hint "証人 x と条件の証明を与え、一意性を残します。"
  refine ⟨x, rfl, ?_⟩
  Hint "条件を満たす別の対象を取ります。"
  intro y hy
  Hint "y = x が仮定にあります。"
  exact hy


Conclusion "置換の準備：恒等対応の一意存在を証明できました。"
