import Game.Topics.CompositionQuotients

World "CompositionQuotients"
Level 18
Title "商集合を通る写像の全射性"

Introduction "元の写像が全射なら、合成の最後にある descend も全射です。"

/-- 商集合を通る写像の全射性。 -/
Statement {α β : Type*} (s : Setoid α) (f : α → β) (h : ∀ a b : α, s.r a b → f a = f b) (hf : Function.Surjective f) : Function.Surjective (TextII.descend s f h) := by
  Hint "命題16.1(4) を適用して合成の全射性に帰着します。"
  Hint (hidden := true) "入力例：`apply TextII.surjectiveOfComp (TextII.projection s) (TextII.descend s f h)`。変数名は画面に合わせてください。"
  apply TextII.surjectiveOfComp (TextII.projection s) (TextII.descend s f h)
  Hint "合成は定義上 f と同じなので hf を使います。"
  Hint (hidden := true) "入力例：`exact hf`。変数名は画面に合わせてください。"
  exact hf

NewTheorem TextII.factorUnique

Conclusion "合成の定理と商写像が結び付きました。\n\n### 証明の流れとLeanの対応\n1. 結論を導く定理の前提を新たな目標とする。 命題16.1(4) を適用して合成の全射性に帰着します。 Lean：`apply TextII.surjectiveOfComp (TextII.projection s) (TextII.descend s f h)`\n2. 得られた証明を現在の結論に適用する。 合成は定義上 f と同じなので hf を使います。 Lean：`exact hf`"
