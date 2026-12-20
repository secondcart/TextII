import Game.Topics.Bijections

World "Bijections"
Level 22
Title "片側逆写像の反例：左の合成"

Introduction "
第21問で左右両方の条件がそろうことには意味がありました。元が `()` 一つの `Unit` と二つの値を持つ `Bool` を使って、片方だけ成り立つ例を調べます。`TextII.oneToTwo` で `Bool` に行き、`TextII.twoToOne` で `Unit` に戻るとどうなりますか。
"

/-- 片側逆写像の反例：左の合成。 -/
Statement : TextII.twoToOne ∘ TextII.oneToTwo = id := by
  Hint "`Unit` の任意の入力 x に対する等号を証明します。"
  Hint (hidden := true) "入力例　`funext x`"
  funext x
  Hint "`Unit` の唯一の元 () の場合だけを考えます。"
  Hint (hidden := true) "入力例　`cases {x}`"
  cases x
  Hint "両辺の値が () であることは定義から成立します。"
  Hint (hidden := true) "入力例　`rfl`"
  rfl

NewDefinition TextII.oneToTwo TextII.twoToOne
NewTheorem TextII.inverseUnique

Conclusion "
### 証明を振り返る
一元の型から出発して戻ると、戻り先の候補は一つしかありません。この向きの合成は必ず恒等写像です。
"
