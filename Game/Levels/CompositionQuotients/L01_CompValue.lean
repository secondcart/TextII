import Game.Topics.CompositionQuotients

World "CompositionQuotients"
Level 1
Title "合成写像の値の復習"

Introduction "
第13回の合成を思い出しましょう。`f : α → β` と `g : β → γ` に対し、`(g ∘ f) a` を計算するとき、先に使う写像と途中の値の型は何でしょうか。
"

/-- 合成写像の値の復習。 -/
Statement {α β γ : Type*} (f : α → β) (g : β → γ) (a : α) : (g ∘ f) a = g (f a) := by
  Hint "合成の定義を一度開いたと考えます。両辺で先に計算するのはどの写像ですか。"
  Hint (hidden := true) "入力例　`rfl`"
  rfl

Conclusion "
### 紙の証明
合成写像の定義では、入力 a に対して f の出力を g の入力に使います。したがって、どの a でも (g ∘ f) a = g (f a) が成り立ちます。
"
