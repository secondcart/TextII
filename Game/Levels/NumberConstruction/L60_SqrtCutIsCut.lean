import Game.Topics.NumberConstruction

open Set

World "NumberConstruction"
Level 60
Title "平方根2に対応するDedekind切断"

Introduction "平方根2に対応するDedekind切断。定義と既習の定理を一つずつ使いましょう。"

/-- 平方根2に対応するDedekind切断。 -/
Statement : TextII.IsCut TextII.sqrtCut := by
  Hint "四つの条件を組み合わせます。"
  Hint (hidden := true) "入力例：`exact ⟨TextII.sqrtCutNonempty, TextII.sqrtCutProper, TextII.sqrtCutDownward, TextII.sqrtCutLarger⟩`。変数名は画面に合わせてください。"
  exact ⟨TextII.sqrtCutNonempty, TextII.sqrtCutProper, TextII.sqrtCutDownward, TextII.sqrtCutLarger⟩

NewTheorem TextII.sqrtCutLarger

Conclusion "この問題をクリアしました。次の問題へ進みましょう。\n\n### 証明の流れとLeanの対応\n1. 得られた証明を現在の結論に適用する。 四つの条件を組み合わせます。 Lean：`exact ⟨TextII.sqrtCutNonempty, TextII.sqrtCutProper, TextII.sqrtCutDownward, TextII.sqrtCutLarger⟩`"
