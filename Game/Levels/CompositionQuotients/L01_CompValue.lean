import Game.Topics.CompositionQuotients

World "CompositionQuotients"
Level 1
Title "合成写像の値の復習"

Introduction "
f は α から β へ、g は β から γ へ写します。合成の式では、a に近い方の関数が先に働きます。
"

/-- 合成写像の値の復習。 -/
Statement {α β γ : Type*} (f : α → β) (g : β → γ) (a : α) : (g ∘ f) a = g (f a) := by
  Hint (strict := true) "a はまず β の元 f a に移ります。そこへ g を作用させると右辺に一致します。"
  Hint (hidden := true) (strict := true) "入力例　`rfl`"
  rfl

Conclusion "
### 紙の証明
合成写像の定義では、入力 a に対して f の出力を g の入力に使います。したがって、どの a でも (g ∘ f) a = g (f a) が成り立ちます。
"
