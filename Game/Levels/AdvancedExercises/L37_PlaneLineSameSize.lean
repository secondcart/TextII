import Game.Topics.AdvancedExercises

open Set

World "AdvancedExercises"
Level 37
Title "実数平面と実数直線の濃度は等しい"

Introduction "
二本の二値列を偶数番目と奇数番目に交互に置きます。どちらも取り出せることを確認してから、三進符号で一本の実数に移します。

実数平面と直線の濃度が同じという主張であり、位相や次元が等しいとは主張していません。
"

/-- 実数平面と実数直線の濃度は等しい。 -/
Statement : Nonempty ((ℝ × ℝ) ≃ ℝ) := by
  Branch
    have hbij := TextII.schroederBernstein _ _ TextII.planeToLineInj TextII.lineToPlaneInj
    Hint "{hbij} から平面と直線を結ぶ写像と、それが全単射であることの証明を取り出しましょう。"
    Hint (hidden := true) "入力例　`rcases {hbij} with ⟨g, hg⟩`"
    rcases hbij with ⟨g, hg⟩
  Hint (strict := true) "第18ワールドで証明した Schröder–Bernstein の定理を両方向の単射に適用します。"
  Hint (hidden := true) (strict := true) "入力例　`rcases TextII.schroederBernstein _ _ TextII.planeToLineInj TextII.lineToPlaneInj with ⟨g,hg⟩`"
  rcases TextII.schroederBernstein _ _ TextII.planeToLineInj TextII.lineToPlaneInj with ⟨g,hg⟩
  Hint "全単射の存在から `Equiv` を構成します。"
  Hint (hidden := true) "入力例　`exact ⟨Equiv.ofBijective {g} {hg}⟩`"
  exact ⟨Equiv.ofBijective g hg⟩

NewTheorem TextII.planeToLineInj TextII.planeLineSameSize

Conclusion "
### 紙の証明
各実数を、有理数との大小を記録する二値列に移す。有理数の稠密性により異なる実数は区別できる。二列を交互に並べて三進符号を取れば平面から直線への単射となる。逆向きには x を (x,0) に送ればよく、両方向の単射から全単射を得る。
"
