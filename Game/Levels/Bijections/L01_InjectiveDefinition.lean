import Game.Topics.Bijections

World "Bijections"
Level 1
Title "単射の定義を読む"

Introduction "単射性は、出力の等号から入力の等号を導く性質です。Leanでは入力は暗黙引数ですが、intro で導入できます。"

/-- 単射の定義を読む。 -/
Statement {α β : Type*} (f : α → β) (h : ∀ a b, f a = f b → a = b) : Function.Injective f := by
  Hint "任意の二つの入力 a, b と出力の等号 hab を導入します。"
  Hint (hidden := true) "入力例：`intro a b hab`。変数名は画面に合わせてください。"
  intro a b hab
  Hint "仮定 h に二つの入力と出力の等号を渡します。"
  Hint (hidden := true) "入力例：`exact h a b hab`。変数名は画面に合わせてください。"
  exact h a b hab

NewDefinition Function.Injective

Conclusion "単射の証明では、入力の等号を結論にします。\n\n### 証明の流れとLeanの対応\n1. 仮定を置くか、任意の対象を固定する。 任意の二つの入力 a, b と出力の等号 hab を導入します。 Lean：`intro a b hab`\n2. 得られた証明を現在の結論に適用する。 仮定 h に二つの入力と出力の等号を渡します。 Lean：`exact h a b hab`"
