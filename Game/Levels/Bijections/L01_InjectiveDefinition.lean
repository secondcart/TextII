import Game.Topics.Bijections

World "Bijections"
Level 1
Title "単射の定義を読む"

Introduction "
第13回の最後に、異なる入力が同じ値に写る例を見ました。出力が等しければ入力も等しいとき、写像は**単射**です。`Function.Injective f` の定義では二つの入力は暗黙の引数です。`intro` で名前を付け、仮定 h に入力と等式を渡してみましょう。
"

/-- 単射の定義を読む。 -/
Statement {α β : Type*} (f : α → β) (h : ∀ a b, f a = f b → a = b) : Function.Injective f := by
  Hint "任意の二つの入力 a, b と出力の等号 hab を導入します。"
  Hint (hidden := true) "入力例　`intro a b hab`"
  intro a b hab
  Hint "仮定 {h} に二つの入力と出力の等号を渡します。"
  Hint (hidden := true) "入力例　`exact {h} {a} {b} {hab}`"
  exact h a b hab

NewDefinition Function.Injective

Conclusion "
### 証明を振り返る
出力が等しい二つの入力を取ったとき、その二つが必ず一致することが単射性です。出力から入力を区別できるかを調べています。
"
