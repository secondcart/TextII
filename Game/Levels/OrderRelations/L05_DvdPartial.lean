import Game.Topics.OrderRelations

World "OrderRelations"
Level 5
Title "正の自然数の整除は半順序"

Introduction "三つの性質を組み合わせます。"

/-- 正の自然数の整除は半順序。表示された命題を証明してください。 -/
Statement : TextII.IsPartialRel TextII.dvdOrder := by
  Hint "反射性と残りの条件に分けます。"
  constructor
  Hint "直前までに証明した反射性を使います。"
  exact TextII.dvdOrderRefl
  Hint "反対称性と推移性を分けます。"
  constructor
  Hint "反対称性を再利用します。"
  exact TextII.dvdOrderAnti
  Hint "推移性を再利用します。"
  exact TextII.dvdOrderTrans

NewTheorem TextII.dvdOrderTrans

Conclusion "整除関係を半順序として利用できるようになりました。"
