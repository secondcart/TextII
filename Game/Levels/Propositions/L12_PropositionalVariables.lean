import Game.Topics.Propositions

World "Propositions"
Level 12
Title "命題変数PとQ"

Introduction "
`P Q : Prop` は二つの命題を表す変数の宣言です。`P ∧ Q` は P と Q がともに成り立つという命題、`→` は含意です。
`P` の真偽を具体的に決める必要はありません。連言の証明を受け取れば、その左側の証明を取り出せます。
"

/-- 命題変数PとQ。表示された命題を証明してください。 -/
Statement (P Q : Prop) : (P ∧ Q) → P := by
  Hint "仮定を置くか、任意の対象を固定する。"
  Hint (hidden := true) "`intro h` で P と Q がともに成り立つという仮定を受け取ります。"
  intro h
  Hint "得られた証明を現在の結論に適用する。"
  Hint (hidden := true) "`exact {h}.1` で連言の左側の証明を使いましょう。"
  exact h.1



Conclusion "
P と Q がともに成り立つなら P は成り立ちます。`h.1` は連言の証明 h から左側の証明を取り出す記法です。`h.2` なら右側です。
P は命題そのものを表す変数であり、h はその連言の証明です。
"
