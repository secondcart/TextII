import Game.Topics.AdvancedExercises

open Set

World "AdvancedExercises"
Level 8
Title "代表元の同値性から商型上の単射性を導く"

Introduction "
第7問の逆を示すには、商型の二元をどのように元の型に戻せばよいでしょうか。

第16回第12問で、射影 `TextII.projection s` が全射であることを示しました。これを使うと、いま比べたい類の代表元を取り出せます。
"

/-- 代表元の同値性から商型上の単射性を導く。 -/
Statement {α β : Type*} (s : Setoid α) (f : α → β) (h : ∀ a b : α, s.r a b → f a = f b) (hf : ∀ a b : α, f a = f b → s.r a b) : Function.Injective (TextII.descend s f h) := by
  Hint "商型の二元と、それらの行き先が一致するという等式を受け取ります。"
  Hint (hidden := true) "入力例　`intro x y hxy`"
  intro x y hxy
  Hint (strict := true) "射影の全射性から `{x}` の代表元を取り出しましょう。"
  Hint (hidden := true) (strict := true) "入力例　`rcases TextII.projectionSurjective {s} {x} with ⟨a,ha⟩`"
  rcases TextII.projectionSurjective s x with ⟨a,ha⟩
  Hint (strict := true) "もう一つの類 `{y}` にも同じ定理を使います。"
  Hint (hidden := true) (strict := true) "入力例　`rcases TextII.projectionSurjective {s} {y} with ⟨b,hb⟩`"
  rcases TextII.projectionSurjective s y with ⟨b,hb⟩
  Hint "`{ha}` と `{hb}` を逆向きに使って、`{hxy}` を代表元の類での等式に直します。"
  Hint (hidden := true) "入力例　`rw [← {ha}, ← {hb}] at {hxy}`"
  rw [← ha, ← hb] at hxy
  Hint "ゴールの両辺も同じ代表元で書き直します。"
  Hint (hidden := true) "入力例　`rw [← {ha}, ← {hb}]`"
  rw [← ha, ← hb]
  Hint "`{hf}` で代表元の同値性を得て、`Quotient.sound` で類の等号に戻しましょう。"
  Hint (hidden := true) "入力例　`exact Quotient.sound ({hf} {a} {b} {hxy})`"
  exact Quotient.sound (hf a b hxy)

NewTheorem TextII.descendInjForward

Conclusion "
### 証明を振り返る
二つの類の代表元を `a, b` とします。類での値が等しければ `f a = f b` なので、仮定から二元は同値です。よって元の二つの類は一致します。
"
