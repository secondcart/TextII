import Game.Topics.CompositionQuotients

World "CompositionQuotients"
Level 21
Title "法2の商型の等号"

Introduction "
第20問で得たのは整数どうしの合同です。法 2 の類を返す写像を降ろすために、この合同をどんな等号に直せばよいでしょうか。
"

/-- 法2の商型の等号。 -/
Statement (a b : ℤ) (h : (TextII.modSetoid 4).r a b) : TextII.qmod 2 a = TextII.qmod 2 b := by
  Hint "同値性から商型の等号を得る `Quotient.sound` を適用します。"
  Hint (hidden := true) "入力例　`apply Quotient.sound`"
  apply Quotient.sound
  Hint "第20問の `TextII.mod4To2Rel` に、法 4 で合同であるという仮定を渡します。"
  Hint (hidden := true) "入力例　`exact TextII.mod4To2Rel {a} {b} {h}`"
  exact TextII.mod4To2Rel a b h

NewTheorem TextII.mod4To2Rel

Conclusion "
### 紙の証明
法 4 の合同から法 2 の合同を導けます。後者は、二つの代表元の法 2 での同値類が一致することを意味します。よって代表元の選び方は値に影響しません。
"
