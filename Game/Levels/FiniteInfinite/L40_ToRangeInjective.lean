import Game.Topics.FiniteInfinite

World "FiniteInfinite"
Level 40
Title "演習17.9準備：像へ制限しても単射"

Introduction "元の写像が単射なら、終域を像にしても単射性は維持されます。"

/-- 演習17.9準備：像へ制限しても単射。 -/
Statement {α β : Type*} (f : α → β) (hf : Function.Injective f) : Function.Injective (TextII.toRange f) := by
  Hint "入力と像での等号を導入します。"
  Hint (hidden := true) "入力例：`intro a b hab`。変数名は画面に合わせてください。"
  intro a b hab
  Hint "元の写像の単射性を適用します。"
  Hint (hidden := true) "入力例：`apply hf`。変数名は画面に合わせてください。"
  apply hf
  Hint "部分型の等号から値の等号を取り出します。"
  Hint (hidden := true) "入力例：`exact congrArg (fun y : Set.range f => y.val) hab`。変数名は画面に合わせてください。"
  exact congrArg (fun y : Set.range f => y.val) hab

NewTheorem TextII.triplePairNoEquiv

Conclusion "像への写像の単射性が得られました。\n\n### 証明の流れとLeanの対応\n1. 仮定を置くか、任意の対象を固定する。 入力と像での等号を導入します。 Lean：`intro a b hab`\n2. 結論を導く定理の前提を新たな目標とする。 元の写像の単射性を適用します。 Lean：`apply hf`\n3. 得られた証明を現在の結論に適用する。 部分型の等号から値の等号を取り出します。 Lean：`exact congrArg (fun y : Set.range f => y.val) hab`"
