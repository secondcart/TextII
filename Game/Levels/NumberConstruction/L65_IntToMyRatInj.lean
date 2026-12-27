import Game.Doc.Support
import Game.Topics.NumberConstruction

open Set

World "NumberConstruction"
Level 65
Title "整数から自作有理数への単射"

Introduction "
第64問で整数を表す組の第二成分を 0 に固定しました。整数を分数で表すなら、分母に何を置くのが自然でしょうか。
"

/-- 整数から自作有理数への単射。 -/
Statement : Function.Injective TextII.intToMyRat := by
  Hint "二つの整数が同じ有理数に写ると仮定します。"
  Hint (hidden := true) "入力例　`intro a b h`"
  intro a b h
  Hint "仮定の写像を開き、どの分数の類が等しいのかを見ます。"
  Hint (hidden := true) "入力例　`unfold TextII.intToMyRat at {h}`"
  unfold TextII.intToMyRat at h
  Hint (strict := true) "`Quotient.exact` で代表元の関係を取り出します。分母が 1 の組を指定しましょう。"
  Hint (hidden := true) (strict := true) "入力例　`have hr : TextII.ratRel (TextII.frac {a} 1 (by norm_num)) (TextII.frac {b} 1 (by norm_num)) := Quotient.exact {h}`"
  have hr : TextII.ratRel (TextII.frac a 1 (by norm_num)) (TextII.frac b 1 (by norm_num)) := Quotient.exact h
  Hint "分母に 1 を代入した交差積の等式に読み替えます。"
  Hint (hidden := true) "入力例　`change {a} * 1 = 1 * {b} at {hr}`"
  change a * 1 = 1 * b at hr
  Hint "左右で 1 を掛ける順序が違うので、`mul_one` と `one_mul` の両方で簡約します。"
  Hint (hidden := true) "入力例　`simp only [mul_one, one_mul] at {hr}`"
  simp only [mul_one, one_mul] at hr
  Hint "残った仮定はもとの二つの整数の等号です。"
  Hint (hidden := true) "入力例　`exact {hr}`"
  exact hr

NewDefinition TextII.intToMyRat
NewTheorem TextII.natToMyIntInj one_mul

Conclusion "
### 証明を振り返る
分母 1 の分数の類が等しければ、交差積の条件は a × 1 = 1 × b です。したがって a = b となり、整数の違いは有理数の中でも保たれます。
"
