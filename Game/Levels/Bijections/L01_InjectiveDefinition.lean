import Game.Topics.Bijections

World "Bijections"
Level 1
Title "単射の定義を読む"

Introduction "単射性は、出力の等号から入力の等号を導く性質です。Leanでは入力は暗黙引数ですが、intro で導入できます。"

/-- 単射の定義を読む。 -/
Statement {α β : Type*} (f : α → β) (h : ∀ a b, f a = f b → a = b) : Function.Injective f := by
  Hint "任意の二つの入力 a, b と出力の等号 hab を導入します。"
  intro a b hab
  Hint "仮定 h に二つの入力と出力の等号を渡します。"
  exact h a b hab

NewDefinition Function.Injective

Conclusion "単射の証明では、入力の等号を結論にします。"
