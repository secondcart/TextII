import Game.Topics.AdvancedExercises

open Set

World "AdvancedExercises"
Level 10
Title "商型上の全射性から元の全射性"

Introduction "
商型上の写像がある値に届くなら、元の写像でもその値に届くでしょうか。

第8問で使った代表元の取り出し方を、今度は原像探しに使います。
"

/-- 商型上の全射性から元の全射性。 -/
Statement {α β : Type*} (s : Setoid α) (f : α → β) (h : ∀ a b : α, s.r a b → f a = f b) (hf : Function.Surjective (TextII.descend s f h)) : Function.Surjective f := by
  Hint "出力を一つ受け取り、その値に移る入力を探します。"
  Hint (hidden := true) "入力例　`intro y`"
  intro y
  Hint (strict := true) "`{hf}` を使い、まず `{y}` に移る同値類を取り出します。"
  Hint (hidden := true) (strict := true) "入力例　`rcases {hf} {y} with ⟨x,hx⟩`"
  rcases hf y with ⟨x,hx⟩
  Hint (strict := true) "射影の全射性で `{x}` を代表元の類として表しましょう。"
  Hint (hidden := true) (strict := true) "入力例　`rcases TextII.projectionSurjective {s} {x} with ⟨a,ha⟩`"
  rcases TextII.projectionSurjective s x with ⟨a,ha⟩
  Hint "`{hx}` の中の同値類を `{ha}` で書き換えます。"
  Hint (hidden := true) "入力例　`rw [← {ha}] at {hx}`"
  rw [← ha] at hx
  Hint "`{hx}` を元の写像の値の等式として読むと、どの元が使えますか。"
  Hint (hidden := true) "入力例　`exact ⟨{a},{hx}⟩`"
  exact ⟨a,hx⟩

NewTheorem TextII.descendInjIff

Conclusion "
### 証明を振り返る
`y` に移る類を一つ取り、その代表元を `a` とします。第6問により `f a = y` です。どの出力にも元の型で原像が見つかります。
"
