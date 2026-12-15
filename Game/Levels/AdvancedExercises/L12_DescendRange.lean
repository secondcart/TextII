import Game.Topics.AdvancedExercises

open Set

World "AdvancedExercises"
Level 12
Title "商型を経由しても像は変わらない"

Introduction "全射性の同値より強い、像そのものの一致を確認します。"

/-- 商型を経由しても像は変わらない。 -/
Statement {α β : Type*} (s : Setoid α) (f : α → β) (h : ∀ a b : α, s.r a b → f a = f b) : Set.range (TextII.descend s f h) = Set.range f := by
  Hint "外延性で任意の値の所属を比較します。"
  ext y
  Hint "二方向に分けます。"
  constructor
  Hint "商型の原像を取り出します。"
  intro hy
  Hint "存在命題を分解します。"
  rcases hy with ⟨x,hx⟩
  Hint "代表元を取ります。"
  rcases TextII.projectionSurjective s x with ⟨a,ha⟩
  Hint "代表元で書き換えます。"
  rw [← ha] at hx
  Hint "元の写像の像に属します。"
  exact ⟨a,hx⟩
  Hint "逆方向の所属を仮定します。"
  intro hy
  Hint "元の原像を取ります。"
  rcases hy with ⟨a,ha⟩
  Hint "その同値類を証人にします。"
  exact ⟨TextII.projection s a,ha⟩

NewTheorem TextII.descendSurjIff

Conclusion "この問題をクリアしました。証明の各段階で使った定義と定理を振り返りましょう。"
