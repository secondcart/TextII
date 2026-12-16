import Game.Topics.AdvancedExercises

open Set

World "AdvancedExercises"
Level 37
Title "演習29.4：実数平面と実数直線の濃度は等しい"

Introduction "実数平面と直線の濃度が同じという主張であり、位相や次元が等しいとは主張していません。"

/-- 演習29.4：実数平面と実数直線の濃度は等しい。 -/
Statement : Nonempty ((ℝ × ℝ) ≃ ℝ) := by
  Hint "第18ワールドで証明した Schröder–Bernstein の定理を両方向の単射に適用します。"
  Hint (hidden := true) "入力例：`rcases TextII.schroederBernstein TextII.planeToLine TextII.lineToPlane TextII.planeToLineInj TextII.lineToPlaneInj with ⟨g,hg⟩`。変数名は画面に合わせてください。"
  rcases TextII.schroederBernstein TextII.planeToLine TextII.lineToPlane TextII.planeToLineInj TextII.lineToPlaneInj with ⟨g,hg⟩
  Hint "全単射の存在から Equiv を構成します。"
  Hint (hidden := true) "入力例：`exact ⟨Equiv.ofBijective g hg⟩`。変数名は画面に合わせてください。"
  exact ⟨Equiv.ofBijective g hg⟩

NewTheorem TextII.planeToLineInj TextII.planeLineSameSize

Conclusion "この問題をクリアしました。第29章の発展演習を終えました。\n\n### 証明の流れとLeanの対応\n1. 仮定を分解し、必要な証人や条件を取り出す。 第18ワールドで証明した Schröder–Bernstein の定理を両方向の単射に適用します。 Lean：`rcases TextII.schroederBernstein TextII.planeToLine TextII.lineToPlane TextII.planeToLineInj TextII.lineToPlaneInj with ⟨g,hg⟩`\n2. 得られた証明を現在の結論に適用する。 全単射の存在から Equiv を構成します。 Lean：`exact ⟨Equiv.ofBijective g hg⟩`"
