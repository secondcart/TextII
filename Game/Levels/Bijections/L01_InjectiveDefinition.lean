import Game.Topics.Bijections

World "Bijections"
Level 1
Title "単射の定義を読む"

Introduction "
単射性は、出力の等号から入力の等号を導く性質です。Leanでは入力は暗黙引数ですが、intro で導入できます。
"

/-- 単射の定義を読む。 -/
Statement {α β : Type*} (f : α → β) (h : ∀ a b, f a = f b → a = b) : Function.Injective f := by
  Hint (strict := true) "任意の二つの入力 a, b と出力の等号 hab を導入します。"
  Hint (hidden := true) (strict := true) "入力例　`intro a b hab`"
  intro a b hab
  Hint (strict := true) "仮定 {h} に二つの入力と出力の等号を渡します。"
  Hint (hidden := true) (strict := true) "入力例　`exact {h} {a} {b} {hab}`"
  exact h a b hab

NewDefinition Function.Injective

Conclusion "
### 証明を振り返る
出力が等しい二つの入力を取ったとき、その二つが必ず一致することが単射性です。出力から入力を区別できるかを調べています。
"
