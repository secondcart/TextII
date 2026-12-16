import Game.Topics.NumberConstruction

open Set

World "NumberConstruction"
Level 49
Title "例26.2：四条件を組み合わせる"

Introduction "例26.2：四条件を組み合わせる。定義と既習の定理を一つずつ使いましょう。"

/-- 例26.2：四条件を組み合わせる。 -/
Statement (r : ℚ) : TextII.IsCut (TextII.rationalCut r) := by
  Hint "四つの条件の証明をまとめます。"
  Hint (hidden := true) "入力例：`exact ⟨TextII.rationalCutNonempty r, TextII.rationalCutProper r, TextII.rationalCutDownward r, TextII.rationalCutLarger r⟩`。変数名は画面に合わせてください。"
  exact ⟨TextII.rationalCutNonempty r, TextII.rationalCutProper r, TextII.rationalCutDownward r, TextII.rationalCutLarger r⟩

NewDefinition TextII.IsCut
NewTheorem TextII.rationalCutLarger

Conclusion "この問題をクリアしました。次の問題へ進みましょう。\n\n### 証明の流れとLeanの対応\n1. 得られた証明を現在の結論に適用する。 四つの条件の証明をまとめます。 Lean：`exact ⟨TextII.rationalCutNonempty r, TextII.rationalCutProper r, TextII.rationalCutDownward r, TextII.rationalCutLarger r⟩`"
