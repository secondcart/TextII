import Game.Topics.CompositionQuotients

World "CompositionQuotients"
Level 10
Title "中間集合の反例：最後は非単射"

Introduction "twoToOne は false と true をともに () に送ります。"

/-- 中間集合の反例：最後は非単射。 -/
Statement : ¬ Function.Injective TextII.twoToOne := by
  Hint "単射と仮定します。"
  intro h
  Hint "二つの出力が等しいことを補助命題にします。"
  have heq : TextII.twoToOne false = TextII.twoToOne true := rfl
  Hint "単射性で入力も等しくなることを導きます。"
  have hbad : false = true := h heq
  Hint "矛盾する等号から目標を閉じます。"
  cases hbad

NewTheorem TextII.oneToTwoNotSurjective

Conclusion "合成が全単射でも最後は単射とは限りません。"
