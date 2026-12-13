import Game.Topics.EquivalenceRelations

World "EquivalenceRelations"
Level 14
Title "分割の準備：交わるブロックは一致する"

Introduction "二つのブロックをそれぞれ同値類に置き換え、命題11.4(1)を利用します。"

/-- 分割の準備：交わるブロックは一致する。表示された命題を証明してください。 -/
Statement {α : Type*} {R : α → α → Prop} (h : Equivalence R) (S T : Set α) (hS : S ∈ TextII.classes R) (hT : T ∈ TextII.classes R) (x : α) (hxS : x ∈ S) (hxT : x ∈ T) : S = T := by
  Hint "S の代表元 a と等号を取り出します。"
  rcases hS with ⟨a, ha⟩
  Hint "S を a の同値類に置き換えます。"
  subst S
  Hint "T の代表元 b と等号を取り出します。"
  rcases hT with ⟨b, hb⟩
  Hint "T を b の同値類に置き換えます。"
  subst T
  Hint "共通の元 x を使い、命題11.4(1)を適用します。"
  exact TextII.classEqOfCommon h a b ⟨x, hxS, hxT⟩


Conclusion "分割の第二条件を証明しました。"
