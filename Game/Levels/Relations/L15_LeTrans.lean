import Game.Topics.Relations

World "Relations"
Level 15
Title "自然数の順序：推移性"

Introduction "
a ≤ b と b ≤ c なら a ≤ c です。

ここで示すのは `TextII.RelTrans TextII.leRel` です。
"

/-- 自然数の順序：推移性。 -/
Statement : TextII.RelTrans TextII.leRel := by
  Hint (strict := true) "推移性の定義を展開します。"
  Hint (hidden := true) (strict := true) "入力例　`unfold TextII.RelTrans`"
  unfold TextII.RelTrans
  Hint (strict := true) "三つの対象と二つの関係を導入します。"
  Hint (hidden := true) (strict := true) "入力例　`intro a b c hab hbc`"
  intro a b c hab hbc
  Hint (strict := true) "不等号の推移律でつなぎます。"
  Hint (hidden := true) (strict := true) "入力例　`exact le_trans {hab} {hbc}`"
  exact le_trans hab hbc

NewTheorem le_trans

Conclusion "
### 証明を振り返る
a ≤ b ≤ c のとき、間の b を取り除いて a ≤ c と結論できます。ここまでで自然数の順序の三つの基本性質がそろいました。
"
