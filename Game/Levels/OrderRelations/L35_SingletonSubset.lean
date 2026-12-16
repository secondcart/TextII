import Game.Topics.OrderRelations

World "OrderRelations"
Level 35
Title "一点集合の包含の補助定理"

Introduction "一点集合が冪集合に属する条件を復習します。"

/-- 一点集合の包含の補助定理。表示された命題を証明してください。 -/
Statement {α : Type*} (X : Set α) (a : α) (ha : a ∈ X) : ({a} : Set α) ∈ Set.powerset X := by
  Hint "一点集合の任意の元を取ります。"
  Hint (hidden := true) "入力例：`intro x hx`。変数名は画面に合わせてください。"
  intro x hx
  Hint (strict := true) "元が a に等しいことを取り出します。"
  Hint (hidden := true) "入力例：`have heq : x = a := Set.mem_singleton_iff.mp hx`。変数名は画面に合わせてください。"
  have heq : x = a := Set.mem_singleton_iff.mp hx
  Hint "x を a に置き換えます。"
  Hint (hidden := true) "入力例：`subst x`。変数名は画面に合わせてください。"
  subst x
  Hint "a が X に属する仮定を使います。"
  Hint (hidden := true) "入力例：`exact ha`。変数名は画面に合わせてください。"
  exact ha

NewTheorem TextII.powersetLeast

Conclusion "この補助定理を使うと反例の所属条件が簡単になります。\n\n### 証明の流れとLeanの対応\n1. 仮定を置くか、任意の対象を固定する。 一点集合の任意の元を取ります。 Lean：`intro x hx`\n2. 後で利用する中間結果を証明する。 元が a に等しいことを取り出します。 Lean：`have heq : x = a := Set.mem_singleton_iff.mp hx`\n3. 等しい対象を置き換える。 x を a に置き換えます。 Lean：`subst x`\n4. 得られた証明を現在の結論に適用する。 a が X に属する仮定を使います。 Lean：`exact ha`"
