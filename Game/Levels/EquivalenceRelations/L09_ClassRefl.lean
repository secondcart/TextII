import Game.Topics.EquivalenceRelations

World "EquivalenceRelations"
Level 9
Title "代表元自身は同値類に属する"

Introduction "h : Equivalence R は三つの性質をまとめた証明です。h.refl で反射性を取り出します。"

/-- 代表元自身は同値類に属する。表示された命題を証明してください。 -/
Statement {α : Type*} {R : α → α → Prop} (h : Equivalence R) (a : α) : a ∈ TextII.eqClass R a := by
  Hint "同値類への所属を関係に翻訳します。"
  change R a a
  Hint "h の反射性を a に適用します。"
  exact h.refl a


Conclusion "同値類は必ず空でありません。"
