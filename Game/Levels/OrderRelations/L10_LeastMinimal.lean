import Game.Topics.OrderRelations

World "OrderRelations"
Level 10
Title "最小元なら極小元"

Introduction "最大元と極大元の関係の双対です。"

/-- 最小元なら極小元。表示された命題を証明してください。 -/
Statement {α : Type*} {R : α → α → Prop} {B : Set α} {m : α} (hR : TextII.IsPartialRel R) (hm : TextII.LeastIn R B m) : TextII.MinimalIn R B m := by
  Hint "所属の証明は既にあります。"
  refine ⟨hm.1, ?_⟩
  Hint "m より真に小さい元が存在すると仮定します。"
  intro h
  Hint "証人と三条件を取り出します。"
  rcases h with ⟨b, hb, hbm, hne⟩
  Hint "最小元なので m は b 以下です。"
  have hmb : R m b := hm.2 b hb
  Hint "反対称性から b = m となり矛盾します。"
  exact hne (hR.2.1 b m hbm hmb)

NewDefinition TextII.MinimalIn
NewTheorem TextII.greatestMaximal

Conclusion "最小元なら極小元です。"
