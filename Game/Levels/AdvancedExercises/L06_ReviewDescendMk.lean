import Game.Topics.AdvancedExercises

open Set

World "AdvancedExercises"
Level 6
Title "商型の代表元に対する計算規則"

Introduction "
同値な元で同じ値を取る関数は商型上に移せます。商型で入力が等しいことは、代表元どうしが同値であることに対応します。

第16ワールドで定義した descend と projection を再利用します。
"

/-- 商型の代表元に対する計算規則。 -/
Statement {α β : Type*} (s : Setoid α) (f : α → β) (h : ∀ a b : α, s.r a b → f a = f b) (a : α) : TextII.descend s f h (TextII.projection s a) = f a := by
  Hint (strict := true) "商型上の写像の定義を思い出しましょう。"
  Hint (hidden := true) (strict := true) "入力例　`rfl`"
  rfl

NewTheorem TextII.productMapUnitSurj

Conclusion "
### 証明を振り返る
商上の写像をある代表元の類に適用すると、もとの写像を代表元に適用した値になります。この式で商上の等号を元の型に戻せます。
"
