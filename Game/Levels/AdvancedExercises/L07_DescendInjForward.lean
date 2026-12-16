import Game.Topics.AdvancedExercises

open Set

World "AdvancedExercises"
Level 7
Title "商型上の単射性から同値関係を得る"

Introduction "写像が同じ値を取る元を同値類で区別できないことを示します。"

/-- 商型上の単射性から同値関係を得る。 -/
Statement {α β : Type*} (s : Setoid α) (f : α → β) (h : ∀ a b : α, s.r a b → f a = f b) (hf : Function.Injective (TextII.descend s f h)) : ∀ a b : α, f a = f b → s.r a b := by
  Hint "任意の二元と値の等号を取ります。"
  Hint (hidden := true) "入力例：`intro a b hab`。変数名は画面に合わせてください。"
  intro a b hab
  Hint (strict := true) "値の等号を商型上の写像についての等号に直します。"
  Hint (hidden := true) "入力例：`have he : TextII.descend s f h (TextII.projection s a) = TextII.descend s f h (TextII.projection s b) := hab`。変数名は画面に合わせてください。"
  have he : TextII.descend s f h (TextII.projection s a) = TextII.descend s f h (TextII.projection s b) := hab
  Hint (strict := true) "単射性で同値類の等号を得ます。"
  Hint (hidden := true) "入力例：`have hq := hf he`。変数名は画面に合わせてください。"
  have hq := hf he
  Hint "代表元の同値関係に戻します。"
  Hint (hidden := true) "入力例：`exact Quotient.exact hq`。変数名は画面に合わせてください。"
  exact Quotient.exact hq

NewTheorem TextII.reviewDescendMk

Conclusion "この問題をクリアしました。証明の各段階で使った定義と定理を振り返りましょう。\n\n### 証明の流れとLeanの対応\n1. 仮定を置くか、任意の対象を固定する。 任意の二元と値の等号を取ります。 Lean：`intro a b hab`\n2. 後で利用する中間結果を証明する。 値の等号を商型上の写像についての等号に直します。 Lean：`have he : TextII.descend s f h (TextII.projection s a) = TextII.descend s f h (TextII.projection s b) := hab`\n3. 後で利用する中間結果を証明する。 単射性で同値類の等号を得ます。 Lean：`have hq := hf he`\n4. 得られた証明を現在の結論に適用する。 代表元の同値関係に戻します。 Lean：`exact Quotient.exact hq`"
