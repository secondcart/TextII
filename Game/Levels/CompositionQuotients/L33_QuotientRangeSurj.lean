import Game.Topics.CompositionQuotients

World "CompositionQuotients"
Level 33
Title "補充：商型から像への写像は全射"

Introduction "像の任意の元には、その値を与える入力が存在します。"

/-- 補充：商型から像への写像は全射。 -/
Statement {α β : Type*} (f : α → β) : Function.Surjective (TextII.quotientToRange f) := by
  Hint "像の任意の元 y を取ります。"
  intro y
  Hint "像への所属証明から元の入力を取り出します。"
  rcases y.property with ⟨a, ha⟩
  Hint "商型の証人として a の同値類を選びます。"
  refine ⟨TextII.projection (TextII.fiberSetoid f) a, ?_⟩
  Hint "部分型の等号を値の等号に帰着します。"
  apply Subtype.ext
  Hint "像の所属から得た等号 ha を利用します。"
  exact ha

NewTheorem TextII.quotientToRangeInjective

Conclusion "像のすべての元に到達します。"
