import Game.Topics.Relations

World "Relations"
Level 4
Title "命題関数としての二項関係"

Introduction "
R : α → β → Prop は二つの対象を順に受け取って命題を返します。lessRel は整数上の厳密な大小関係です。
"

/-- 命題関数としての二項関係。 -/
Statement : TextII.lessRel 2 5 := by
  Hint (strict := true) "定義や等式を使って、目標を `2 < 5` の形に整えましょう。"
  Hint (hidden := true) (strict := true) "入力例　`unfold TextII.lessRel`"
  unfold TextII.lessRel
  Hint (strict := true) "2 < 5 を数値計算で証明します。"
  Hint (hidden := true) (strict := true) "入力例　`norm_num`"
  norm_num

NewDefinition TextII.lessRel

Conclusion "
### 紙の証明
この関係は、第一の整数が第二の整数より小さいという条件で定義されている。2 と 5 をこの順に代入すれば 2 < 5 となり、実際に成り立つ。
"
