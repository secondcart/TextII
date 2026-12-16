import Game.Topics.CompositionQuotients

World "CompositionQuotients"
Level 32
Title "補充：商型から像への写像は単射"

Introduction "
商写像の全射性で二つの商型の元を代表元で表し、同じ値を取れば同値であるという定義に戻ります。
"

/-- 補充：商型から像への写像は単射。 -/
Statement {α β : Type*} (f : α → β) : Function.Injective (TextII.quotientToRange f) := by
  Hint (strict := true) "任意の二つの商型の元と出力の等号を導入します。"
  Hint (hidden := true) (strict := true) "入力例　`intro q r hqr`"
  intro q r hqr
  Hint (strict := true) "{q} の代表元 a を得ます。"
  Hint (hidden := true) (strict := true) "入力例　`rcases TextII.projectionSurjective (TextII.fiberSetoid {f}) {q} with ⟨a, ha⟩`"
  rcases TextII.projectionSurjective (TextII.fiberSetoid f) q with ⟨a, ha⟩
  Hint (strict := true) "{r} の代表元 b を得ます。"
  Hint (hidden := true) (strict := true) "入力例　`rcases TextII.projectionSurjective (TextII.fiberSetoid {f}) {r} with ⟨b, hb⟩`"
  rcases TextII.projectionSurjective (TextII.fiberSetoid f) r with ⟨b, hb⟩
  Hint (strict := true) "出力の等号を代表元の形に書き換えます。"
  Hint (hidden := true) (strict := true) "入力例　`rw [← {ha}, ← {hb}] at {hqr}`"
  rw [← ha, ← hb] at hqr
  Hint (strict := true) "目標も代表元の形に書き換えます。"
  Hint (hidden := true) (strict := true) "入力例　`rw [← {ha}, ← {hb}]`"
  rw [← ha, ← hb]
  Hint (strict := true) "部分型の値の等号を取り出します。途中で使う `{f} {a} = {f} {b}` を先に示しましょう。"
  Hint (hidden := true) (strict := true) "入力例　`have heq : {f} {a} = {f} {b} := congrArg (fun y : Set.range {f} => y.val) {hqr}`"
  have heq : f a = f b := congrArg (fun y : Set.range f => y.val) hqr
  Hint (strict := true) "同値性から商型の等号を導きます。"
  Hint (hidden := true) (strict := true) "入力例　`exact Quotient.sound {heq}`"
  exact Quotient.sound heq

Conclusion "
### 証明を振り返る
出力が等しい二つの類から代表元を取ると、代表元は定義により同値です。したがって二つの類そのものが一致します。
"
