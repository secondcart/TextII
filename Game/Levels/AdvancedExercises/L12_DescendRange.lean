import Game.Topics.AdvancedExercises

open Set

World "AdvancedExercises"
Level 12
Title "商型を経由しても像は変わらない"

Introduction "
全射でない写像でも、商型を通す前後で到達できる値の集合は一致するでしょうか。

第11問で原像を取り替えた議論を、像に入る値ごとに試します。
"

/-- 商型を経由しても像は変わらない。 -/
Statement {α β : Type*} (s : Setoid α) (f : α → β) (h : ∀ a b : α, s.r a b → f a = f b) : Set.range (TextII.descend s f h) = Set.range f := by
  Hint "外延性で二つの像を任意の値で比べます。"
  Hint (hidden := true) "入力例　`ext y`"
  ext y
  Hint "所属の同値を両方向の含意に分けます。"
  Hint (hidden := true) "入力例　`constructor`"
  constructor
  Hint "まず商型上の写像の像に `{y}` が入ると仮定します。"
  Hint (hidden := true) "入力例　`intro hy`"
  intro hy
  Hint "`{hy}` から `{y}` に移る類と等式を取り出します。"
  Hint (hidden := true) "入力例　`rcases {hy} with ⟨x,hx⟩`"
  rcases hy with ⟨x,hx⟩
  Hint (strict := true) "`{x}` はどの元の類でしょうか。射影の全射性を使います。"
  Hint (hidden := true) (strict := true) "入力例　`rcases TextII.projectionSurjective {s} {x} with ⟨a,ha⟩`"
  rcases TextII.projectionSurjective s x with ⟨a,ha⟩
  Hint "`{ha}` で `{hx}` の入力を代表元の類に直します。"
  Hint (hidden := true) "入力例　`rw [← {ha}] at {hx}`"
  rw [← ha] at hx
  Hint "第6問の計算規則で `{hx}` を読み、元の型の原像を渡しましょう。"
  Hint (hidden := true) "入力例　`exact ⟨{a},{hx}⟩`"
  exact ⟨a,hx⟩
  Hint "逆に、`{y}` が元の写像の像に入ると仮定します。"
  Hint (hidden := true) "入力例　`intro hy`"
  intro hy
  Hint "`{hy}` から元の型の原像を取り出します。"
  Hint (hidden := true) "入力例　`rcases {hy} with ⟨a,ha⟩`"
  rcases hy with ⟨a,ha⟩
  Hint "`{a}` をその類に送り、`{ha}` を値の等式に使います。"
  Hint (hidden := true) "入力例　`exact ⟨TextII.projection {s} {a},{ha}⟩`"
  exact ⟨TextII.projection s a,ha⟩

NewTheorem TextII.descendSurjIff

Conclusion "
### 証明を振り返る
代表元から類へ、類から代表元へと原像を取り替えても、出力は変わりません。この議論は値ごとにできるので、終域全体を覆うという仮定は不要です。
"
