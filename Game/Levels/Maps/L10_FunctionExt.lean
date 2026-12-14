import Game.Topics.Maps

World "Maps"
Level 10
Title "写像の外延性を使う"

Introduction "集合の外延性は所属条件を比較します。写像の外延性 funext は、同じ定義域・終域を持つ写像について各入力の値を比較します。"

/-- 写像の外延性を使う。表示された命題を証明してください。 -/
Statement {α β : Type*} (f g : α → β) (h : ∀ x, f x = g x) : f = g := by
  Hint "funext x で任意の入力 x における値の等号に帰着します。"
  funext x
  Hint "仮定 h を入力 x に適用します。"
  exact h x

NewTactic funext

Conclusion "全ての入力で一致すれば写像は等しいです。"
