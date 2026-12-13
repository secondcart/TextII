import Game.Topics.OrderRelations

World "OrderRelations"
Level 2
Title "正の自然数の整除：反射性"

Introduction "教科書の自然数は正の自然数です。第4回で定義した PosNat を使用します。"

/-- 正の自然数の整除：反射性。表示された命題を証明してください。 -/
Statement : TextII.RelRefl TextII.dvdOrder := by
  Hint "任意の正の自然数 a を取ります。"
  intro a
  Hint "整除関係を元の自然数の整除に変えます。"
  change a.val ∣ a.val
  Hint "商として 1 を選びます。"
  refine ⟨1, ?_⟩
  Hint "a の値がその値の 1 倍であることを示します。"
  ring

NewDefinition TextII.dvdOrder
NewTheorem TextII.subsetPartial

Conclusion "0 を除いた部分型であることを意識しましょう。"
