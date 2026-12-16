import Game.Topics.CompositionQuotients

World "CompositionQuotients"
Level 33
Title "補充：商型から像への写像は全射"

Introduction "像の任意の元には、その値を与える入力が存在します。"

/-- 補充：商型から像への写像は全射。 -/
Statement {α β : Type*} (f : α → β) : Function.Surjective (TextII.quotientToRange f) := by
  Hint "像の任意の元 y を取ります。"
  Hint (hidden := true) "入力例：`intro y`。変数名は画面に合わせてください。"
  intro y
  Hint "像への所属証明から元の入力を取り出します。"
  Hint (hidden := true) "入力例：`rcases y.property with ⟨a, ha⟩`。変数名は画面に合わせてください。"
  rcases y.property with ⟨a, ha⟩
  Hint "商型の証人として a の同値類を選びます。"
  Hint (hidden := true) "入力例：`refine ⟨TextII.projection (TextII.fiberSetoid f) a, ?_⟩`。変数名は画面に合わせてください。"
  refine ⟨TextII.projection (TextII.fiberSetoid f) a, ?_⟩
  Hint "部分型の等号を値の等号に帰着します。"
  Hint (hidden := true) "入力例：`apply Subtype.ext`。変数名は画面に合わせてください。"
  apply Subtype.ext
  Hint "像の所属から得た等号 ha を利用します。"
  Hint (hidden := true) "入力例：`exact ha`。変数名は画面に合わせてください。"
  exact ha

NewTheorem TextII.quotientToRangeInjective

Conclusion "像のすべての元に到達します。\n\n### 証明の流れとLeanの対応\n1. 仮定を置くか、任意の対象を固定する。 像の任意の元 y を取ります。 Lean：`intro y`\n2. 仮定を分解し、必要な証人や条件を取り出す。 像への所属証明から元の入力を取り出します。 Lean：`rcases y.property with ⟨a, ha⟩`\n3. 現在のゴールに対応する証明操作を行う。 商型の証人として a の同値類を選びます。 Lean：`refine ⟨TextII.projection (TextII.fiberSetoid f) a, ?_⟩`\n4. 結論を導く定理の前提を新たな目標とする。 部分型の等号を値の等号に帰着します。 Lean：`apply Subtype.ext`\n5. 得られた証明を現在の結論に適用する。 像の所属から得た等号 ha を利用します。 Lean：`exact ha`"
