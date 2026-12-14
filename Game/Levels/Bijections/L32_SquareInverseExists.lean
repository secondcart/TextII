import Game.Topics.Bijections

World "Bijections"
Level 32
Title "総仕上げ：平方写像の逆写像の存在"

Introduction "非負実数上の平方写像について、定理14.3を再利用します。"

/-- 総仕上げ：平方写像の逆写像の存在。 -/
Statement : ∃ g : TextII.NonnegReal → TextII.NonnegReal, g ∘ TextII.squareOnNonneg = id ∧ TextII.squareOnNonneg ∘ g = id := by
  Hint "定理14.3の順方向を使って、逆写像の存在を全単射性に帰着します。"
  apply (TextII.bijectiveIffInverse TextII.squareOnNonneg).mp
  Hint "前問で証明した全単射性を使います。"
  exact TextII.squareOnNonnegBijective

NewTheorem TextII.squareOnNonnegBijective TextII.affineLeft TextII.affineRight TextII.oneToTwoLeft TextII.oneToTwoNotRight

Conclusion "全単射と逆写像の存在を結び付けられました。次は像と逆像に進みます。"
