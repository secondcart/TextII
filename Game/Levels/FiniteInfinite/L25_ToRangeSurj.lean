import Game.Topics.FiniteInfinite

World "FiniteInfinite"
Level 25
Title "終域を像に変更した写像は全射"

Introduction "第16回の TextII.toRange を再利用します。元の写像 f 自体が全射である必要はありません。"

/-- 終域を像に変更した写像は全射。 -/
Statement {α β : Type*} (f : α → β) : Function.Surjective (TextII.toRange f) := by
  Hint "像の任意の元 y を取ります。"
  intro y
  Hint "像への所属条件から入力 a を得ます。"
  rcases y.property with ⟨a, ha⟩
  Hint "証人として a を選びます。"
  refine ⟨a, ?_⟩
  Hint "部分型の等号を値の等号に帰着します。"
  apply Subtype.ext
  Hint "像の所属から得た等号を使います。"
  exact ha

NewTheorem TextII.finSubsetNumbering

Conclusion "像を終域にすると全射になります。"
