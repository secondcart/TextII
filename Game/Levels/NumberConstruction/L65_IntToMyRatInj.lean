import Game.Topics.NumberConstruction

open Set

World "NumberConstruction"
Level 65
Title "整数から自作有理数への単射"

Introduction "
数の範囲を広げるとき、元の二つの値が一つに潰れないことを調べます。商型の等号を代表元の同値性まで戻して比べます。

二つの入力に対して出力が等しいと仮定します。出力のどの情報から元の入力を復元できるでしょうか。
"

/-- 整数から自作有理数への単射。 -/
Statement : Function.Injective TextII.intToMyRat := by
  Hint (strict := true) "像が等しいと仮定します。"
  Hint (hidden := true) (strict := true) "入力例　`intro a b h`"
  intro a b h
  Hint (strict := true) "代表元の等号を明示します。"
  Hint (hidden := true) (strict := true) "入力例　`unfold TextII.intToMyRat at {h}`"
  unfold TextII.intToMyRat at h
  Hint (strict := true) "代表元の同値関係を得ます。"
  Hint (hidden := true) (strict := true) "入力例　`have hr : TextII.ratRel (TextII.frac {a} 1 (by norm_num)) (TextII.frac {b} 1 (by norm_num)) := Quotient.exact {h}`"
  have hr : TextII.ratRel (TextII.frac a 1 (by norm_num)) (TextII.frac b 1 (by norm_num)) := Quotient.exact h
  Hint (strict := true) "交差積を展開します。仮定の型を定義の中身で読み替えます。"
  Hint (hidden := true) (strict := true) "入力例　`change {a} * 1 = 1 * {b} at {hr}`"
  change a * 1 = 1 * b at hr
  Hint (strict := true) "1との積を簡約します。"
  Hint (hidden := true) (strict := true) "入力例　`simp only [mul_one, one_mul] at {hr}`"
  simp only [mul_one, one_mul] at hr
  Hint (strict := true) "仮定の中から、目標と同じ命題を探してください。"
  Hint (hidden := true) (strict := true) "入力例　`exact {hr}`"
  exact hr

NewDefinition TextII.intToMyRat
NewTheorem TextII.natToMyIntInj

Conclusion "
### 証明を振り返る
整数を分母 1 の分数に移すと、同じ有理数を表す条件は a × 1 = 1 × b になります。したがって元の整数は等しく、埋め込みは単射です。
"
