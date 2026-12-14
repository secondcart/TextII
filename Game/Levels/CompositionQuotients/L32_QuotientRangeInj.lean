import Game.Topics.CompositionQuotients

World "CompositionQuotients"
Level 32
Title "補充：商型から像への写像は単射"

Introduction "商写像の全射性で二つの商型の元を代表元で表し、同じ値を取れば同値であるという定義に戻ります。"

/-- 補充：商型から像への写像は単射。 -/
Statement {α β : Type*} (f : α → β) : Function.Injective (TextII.quotientToRange f) := by
  Hint "任意の二つの商型の元と出力の等号を導入します。"
  intro q r hqr
  Hint "q の代表元 a を得ます。"
  rcases TextII.projectionSurjective (TextII.fiberSetoid f) q with ⟨a, ha⟩
  Hint "r の代表元 b を得ます。"
  rcases TextII.projectionSurjective (TextII.fiberSetoid f) r with ⟨b, hb⟩
  Hint "出力の等号を代表元の形に書き換えます。"
  rw [← ha, ← hb] at hqr
  Hint "目標も代表元の形に書き換えます。"
  rw [← ha, ← hb]
  Hint "部分型の値の等号を取り出します。"
  have heq : f a = f b := congrArg (fun y : Set.range f => y.val) hqr
  Hint "同値性から商型の等号を導きます。"
  exact Quotient.sound heq


Conclusion "同じ値を取る入力は既に商型で同一視されています。"
