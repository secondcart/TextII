import Game.Topics.Propositions

World "Propositions"
Level 12
Title "命題変数PとQ"

Introduction "
`P Q : Prop` は二つの命題を表す変数の宣言です。`P ∧ Q` は P と Q がともに成り立つという命題、`→` は含意です。
`P` の真偽を具体的に決める必要はありません。連言の証明を受け取れば、その左側の証明を取り出せます。
"

/-- 命題変数PとQ。 -/
Statement (P Q : Prop) : (P ∧ Q) → P := by
  Hint (strict := true) "「P かつ Q」が成り立つときの話なので、二つの情報をまとめて受け取ります。"
  Hint (hidden := true) (strict := true) "入力例　`intro h`"
  intro h
  Hint (strict := true) "結論は P です。連言の左側だけを取り出せば十分です。"
  Hint (hidden := true) (strict := true) "入力例　`exact {h}.1`"
  exact h.1

Conclusion "
### 紙の証明
P と Q がともに成り立つなら P は成り立ちます。`h.1` は連言の証明 h から左側の証明を取り出す記法です。`h.2` なら右側です。
P は命題そのものを表す変数であり、h はその連言の証明です。
"
