import Game.Topics.StructureIsomorphisms

open Set

World "StructureIsomorphisms"
Level 9
Title "等号だけの関係は半順序"

Introduction "等号だけの関係は半順序。定義と既習の定理を一つずつ使いましょう。"

/-- 等号だけの関係は半順序。 -/
Statement : TextII.RelRefl TextII.eqOrder ∧ TextII.RelAntisymm TextII.eqOrder ∧ TextII.RelTrans TextII.eqOrder := by
  Hint "反射性・反対称性・推移性を示します。"
  Hint (hidden := true) "入力例：`refine ⟨?_, ?_, ?_⟩`。変数名は画面に合わせてください。"
  refine ⟨?_, ?_, ?_⟩
  Hint "任意の元を取ります。"
  Hint (hidden := true) "入力例：`intro x`。変数名は画面に合わせてください。"
  intro x
  Hint "等号の反射性です。"
  Hint (hidden := true) "入力例：`rfl`。変数名は画面に合わせてください。"
  rfl
  Hint "反対称性の仮定を取ります。"
  Hint (hidden := true) "入力例：`intro x y hxy hyx`。変数名は画面に合わせてください。"
  intro x y hxy hyx
  Hint "第一の関係が既に等号です。"
  Hint (hidden := true) "入力例：`exact hxy`。変数名は画面に合わせてください。"
  exact hxy
  Hint "推移性の仮定を取ります。"
  Hint (hidden := true) "入力例：`intro x y z hxy hyz`。変数名は画面に合わせてください。"
  intro x y z hxy hyz
  Hint "等号の推移性です。"
  Hint (hidden := true) "入力例：`exact Eq.trans hxy hyz`。変数名は画面に合わせてください。"
  exact Eq.trans hxy hyz

NewDefinition TextII.eqOrder
NewTheorem TextII.shiftOrderIsoApply

Conclusion "この問題をクリアしました。次の問題へ進みましょう。\n\n### 証明の流れとLeanの対応\n1. 現在のゴールに対応する証明操作を行う。 反射性・反対称性・推移性を示します。 Lean：`refine ⟨?_, ?_, ?_⟩`\n2. 仮定を置くか、任意の対象を固定する。 任意の元を取ります。 Lean：`intro x`\n3. 両辺が定義上等しいことを確認する。 等号の反射性です。 Lean：`rfl`\n4. 仮定を置くか、任意の対象を固定する。 反対称性の仮定を取ります。 Lean：`intro x y hxy hyx`\n5. 得られた証明を現在の結論に適用する。 第一の関係が既に等号です。 Lean：`exact hxy`\n6. 仮定を置くか、任意の対象を固定する。 推移性の仮定を取ります。 Lean：`intro x y z hxy hyz`\n7. 得られた証明を現在の結論に適用する。 等号の推移性です。 Lean：`exact Eq.trans hxy hyz`"
