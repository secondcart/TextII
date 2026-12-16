import Game.Topics.CompositionQuotients

World "CompositionQuotients"
Level 21
Title "法2の商型の等号"

Introduction "
法 4 で合同な整数の差は 4 の倍数です。その差が別の法でも必ず倍数になるかを考えると、商型上に写像が作れるかが分かります。

法4で同値な代表元の出力は法2で等しくなります。
"

/-- 法2の商型の等号。 -/
Statement (a b : ℤ) (h : (TextII.modSetoid 4).r a b) : TextII.qmod 2 a = TextII.qmod 2 b := by
  Hint (strict := true) "同値性から商型の等号を得る Quotient.sound を適用します。"
  Hint (hidden := true) (strict := true) "入力例　`apply Quotient.sound`"
  apply Quotient.sound
  Hint (strict := true) "前問の定理に法4の合同を渡します。"
  Hint (hidden := true) (strict := true) "入力例　`exact TextII.mod4To2Rel {a} {b} {h}`"
  exact TextII.mod4To2Rel a b h

NewTheorem TextII.mod4To2Rel

Conclusion "
### 紙の証明
法 4 の合同から法 2 の合同を導けます。後者は、二つの代表元の法 2 での同値類が一致することを意味します。よって代表元の選び方は値に影響しません。
"
