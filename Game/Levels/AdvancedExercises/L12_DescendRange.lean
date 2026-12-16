import Game.Topics.AdvancedExercises

open Set

World "AdvancedExercises"
Level 12
Title "商型を経由しても像は変わらない"

Introduction "
同値な元で同じ値を取る関数は商型上に移せます。商型で入力が等しいことは、代表元どうしが同値であることに対応します。

全射性の同値より強い、像そのものの一致を確認します。
"

/-- 商型を経由しても像は変わらない。 -/
Statement {α β : Type*} (s : Setoid α) (f : α → β) (h : ∀ a b : α, s.r a b → f a = f b) : Set.range (TextII.descend s f h) = Set.range f := by
  Hint (strict := true) "外延性で任意の値の所属を比較します。"
  Hint (hidden := true) (strict := true) "入力例　`ext y`"
  ext y
  Hint (strict := true) "同値を二方向に分けます。最初は `{y} ∈ range (TextII.descend {s} {f} {h}) → {y} ∈ range {f}` です。"
  Hint (hidden := true) (strict := true) "入力例　`constructor`"
  constructor
  Hint (strict := true) "商型の原像を取り出します。"
  Hint (hidden := true) (strict := true) "入力例　`intro hy`"
  intro hy
  Hint (strict := true) "存在命題を分解します。"
  Hint (hidden := true) (strict := true) "入力例　`rcases {hy} with ⟨x,hx⟩`"
  rcases hy with ⟨x,hx⟩
  Hint (strict := true) "代表元を取ります。"
  Hint (hidden := true) (strict := true) "入力例　`rcases TextII.projectionSurjective {s} {x} with ⟨a,ha⟩`"
  rcases TextII.projectionSurjective s x with ⟨a,ha⟩
  Hint (strict := true) "代表元で書き換えます。"
  Hint (hidden := true) (strict := true) "入力例　`rw [← {ha}] at {hx}`"
  rw [← ha] at hx
  Hint (strict := true) "目標は `{y} ∈ range {f}` です。元の写像の像に属します。"
  Hint (hidden := true) (strict := true) "入力例　`exact ⟨{a},{hx}⟩`"
  exact ⟨a,hx⟩
  Hint (strict := true) "逆方向の所属を仮定します。"
  Hint (hidden := true) (strict := true) "入力例　`intro hy`"
  intro hy
  Hint (strict := true) "元の原像を取ります。"
  Hint (hidden := true) (strict := true) "入力例　`rcases {hy} with ⟨a,ha⟩`"
  rcases hy with ⟨a,ha⟩
  Hint (strict := true) "目標は `{y} ∈ range (TextII.descend {s} {f} {h})` です。その同値類を証人にします。"
  Hint (hidden := true) (strict := true) "入力例　`exact ⟨TextII.projection {s} {a},{ha}⟩`"
  exact ⟨TextII.projection s a,ha⟩

NewTheorem TextII.descendSurjIff

Conclusion "
### 証明を振り返る
代表元を類に送っても値は同じで、逆に各類には代表元があります。したがって商を通す前後で実現できる出力の集合は変わりません。
"
