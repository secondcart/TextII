import Game.Topics.AdvancedExercises

open Set

World "AdvancedExercises"
Level 37
Title "実数平面と実数直線の濃度は等しい"

Introduction "
第36問の単射が直線のすべての点に届かなくても、平面と直線の濃度は比べられるでしょうか。

第24問では逆向きの単射を作りました。第18回の Schröder–Bernstein の定理に必要な仮定と、今そろっている二つの結果を見比べましょう。
"

/-- 実数平面と実数直線の濃度は等しい。 -/
Statement : Nonempty ((ℝ × ℝ) ≃ ℝ) := by
  Branch
    have hbij := TextII.schroederBernstein _ _ TextII.planeToLineInj TextII.lineToPlaneInj
    Hint "{hbij} から平面と直線を結ぶ写像と、それが全単射であることの証明を取り出しましょう。"
    Hint (hidden := true) "入力例　`rcases {hbij} with ⟨g, hg⟩`"
    rcases hbij with ⟨g, hg⟩
  Hint (strict := true) "二つの単射を平面から直線、直線から平面の順に渡し、得られる全単射とその証明を取り出します。"
  Hint (hidden := true) (strict := true) "入力例　`rcases TextII.schroederBernstein _ _ TextII.planeToLineInj TextII.lineToPlaneInj with ⟨g,hg⟩`"
  rcases TextII.schroederBernstein _ _ TextII.planeToLineInj TextII.lineToPlaneInj with ⟨g,hg⟩
  Hint "`{g}` と全単射性 `{hg}` を `Equiv.ofBijective` でまとめ、`Nonempty` の証人にします。"
  Hint (hidden := true) "入力例　`exact ⟨Equiv.ofBijective {g} {hg}⟩`"
  exact ⟨Equiv.ofBijective g hg⟩

NewTheorem TextII.planeToLineInj TextII.planeLineSameSize
DisabledTheorem TextII.planeLineSameSize

Conclusion "
### 紙の証明
平面の各点を二本の比較列にし、交互に並べて三進級数で表すと、直線への単射が得られます。逆向きには `x` を `(x, 0)` に送れます。Schröder–Bernstein の定理により全単射が存在します。Lean では `Equiv.ofBijective` を使い、逆写像を備えた対応として取り出しました。

### 紙で考える課題
`ℝ × ℝ` から二本の二値列、一本の二値列、実数へと進む図を描き、各段階で異なる入力を区別できる理由を書いてください。`TextII.planeToLine` が全射でないことを示し、それでも全単射の存在が言える理由を説明してください。
"
