import Game.Topics.OrderRelations

World "OrderRelations"
Level 9
Title "最大元なら極大元"

Introduction "極大元は自分より真に大きい元がない元です。最大元の条件より弱い条件です。"

/-- 最大元なら極大元。表示された命題を証明してください。 -/
Statement {α : Type*} {R : α → α → Prop} {B : Set α} {m : α} (hR : TextII.IsPartialRel R) (hm : TextII.GreatestIn R B m) : TextII.MaximalIn R B m := by
  Hint "最大元の所属を極大元の所属に使います。"
  refine ⟨hm.1, ?_⟩
  Hint "m より真に大きい元があると仮定します。"
  intro h
  Hint "元 b と所属・順序・非等号を取り出します。"
  rcases h with ⟨b, hb, hmb, hne⟩
  Hint "最大元の定義から b は m 以下です。"
  have hbm : R b m := hm.2 b hb
  Hint "反対称性による等号が非等号と矛盾します。"
  exact hne (hR.2.1 m b hmb hbm)

NewDefinition TextII.MaximalIn
NewTheorem TextII.leastUnique

Conclusion "最大元なら必ず極大元です。"
