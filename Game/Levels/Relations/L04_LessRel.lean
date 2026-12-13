import Game.Topics.Relations

World "Relations"
Level 4
Title "命題関数としての二項関係"

Introduction "R : α → β → Prop は二つの対象を順に受け取って命題を返します。lessRel は整数上の厳密な大小関係です。"

/-- 命題関数としての二項関係。表示された命題を証明してください。 -/
Statement : TextII.lessRel 2 5 := by
  Hint "`unfold TextII.lessRel` で定義を展開します。"
  unfold TextII.lessRel
  Hint "2 < 5 を数値計算で証明します。"
  norm_num

NewDefinition TextII.lessRel

Conclusion "関係を定義したら、unfold で元の命題に戻せます。"
