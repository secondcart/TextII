import Game.Topics.Bijections

World "Bijections"
Level 32
Title "総仕上げ：平方写像の逆写像の存在"

Introduction "
平方写像について定義域と終域を別々に変えます。負の出力を除くことと、符号だけ違う二つの入力を除くことの効果を比べます。

非負実数上の平方写像について、全単射と逆写像の対応を再利用します。
"

/-- 総仕上げ：平方写像の逆写像の存在。 -/
Statement : ∃ g : TextII.NonnegReal → TextII.NonnegReal, g ∘ TextII.squareOnNonneg = id ∧ TextII.squareOnNonneg ∘ g = id := by
  Hint (strict := true) "全単射と逆写像の対応の順方向を使って、逆写像の存在を全単射性に帰着します。"
  Hint (hidden := true) (strict := true) "入力例　`apply (TextII.bijectiveIffInverse TextII.squareOnNonneg).mp`"
  apply (TextII.bijectiveIffInverse TextII.squareOnNonneg).mp
  Hint (strict := true) "前問で証明した全単射性を使います。"
  Hint (hidden := true) (strict := true) "入力例　`exact TextII.squareOnNonnegBijective`"
  exact TextII.squareOnNonnegBijective

NewTheorem TextII.squareOnNonnegBijective TextII.affineLeft TextII.affineRight TextII.oneToTwoLeft TextII.oneToTwoNotRight

Conclusion "
### 証明を振り返る
非負実数上の平方写像は全単射なので両側の逆写像が存在します。それが各非負実数にその非負の平方根を対応させる写像です。
"
