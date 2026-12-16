import Game.Topics.FiniteInfinite

World "FiniteInfinite"
Level 25
Title "終域を像に変更した写像は全射"

Introduction "第16回の TextII.toRange を再利用します。元の写像 f 自体が全射である必要はありません。"

/-- 終域を像に変更した写像は全射。 -/
Statement {α β : Type*} (f : α → β) : Function.Surjective (TextII.toRange f) := by
  Hint "像の任意の元 y を取ります。"
  Hint (hidden := true) "入力例：`intro y`。変数名は画面に合わせてください。"
  intro y
  Hint "像への所属条件から入力 a を得ます。"
  Hint (hidden := true) "入力例：`rcases y.property with ⟨a, ha⟩`。変数名は画面に合わせてください。"
  rcases y.property with ⟨a, ha⟩
  Hint "証人として a を選びます。"
  Hint (hidden := true) "入力例：`refine ⟨a, ?_⟩`。変数名は画面に合わせてください。"
  refine ⟨a, ?_⟩
  Hint "部分型の等号を値の等号に帰着します。"
  Hint (hidden := true) "入力例：`apply Subtype.ext`。変数名は画面に合わせてください。"
  apply Subtype.ext
  Hint "像の所属から得た等号を使います。"
  Hint (hidden := true) "入力例：`exact ha`。変数名は画面に合わせてください。"
  exact ha

NewTheorem TextII.finSubsetNumbering

Conclusion "像を終域にすると全射になります。\n\n### 証明の流れとLeanの対応\n1. 仮定を置くか、任意の対象を固定する。 像の任意の元 y を取ります。 Lean：`intro y`\n2. 仮定を分解し、必要な証人や条件を取り出す。 像への所属条件から入力 a を得ます。 Lean：`rcases y.property with ⟨a, ha⟩`\n3. 現在のゴールに対応する証明操作を行う。 証人として a を選びます。 Lean：`refine ⟨a, ?_⟩`\n4. 結論を導く定理の前提を新たな目標とする。 部分型の等号を値の等号に帰着します。 Lean：`apply Subtype.ext`\n5. 得られた証明を現在の結論に適用する。 像の所属から得た等号を使います。 Lean：`exact ha`"
