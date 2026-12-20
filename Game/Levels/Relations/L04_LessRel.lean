import Game.Topics.Relations

World "Relations"
Level 4
Title "命題関数としての二項関係"

Introduction "
順序対を集合に入れるかどうかを、二つの引数を持つ命題関数 `R : α → β → Prop` で表すこともできます。ここでは整数の大小を比べる `TextII.lessRel` を使います。
"

/-- 命題関数としての二項関係。 -/
Statement : TextII.lessRel 2 5 := by
  Hint "整数の大小を比べる関係の定義を開きましょう。"
  Hint (hidden := true) "入力例　`unfold TextII.lessRel`"
  unfold TextII.lessRel
  Hint "2 < 5 を数値計算で証明します。"
  Hint (hidden := true) "入力例　`norm_num`"
  norm_num

NewDefinition TextII.lessRel

Conclusion "
### 紙の証明
`TextII.lessRel` は、第一の整数が第二の整数より小さいかを調べます。2 と 5 をこの順に渡すと `2 < 5` となるので、関係が成り立ちます。
"
