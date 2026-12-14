import Game.Topics.CompositionQuotients

World "CompositionQuotients"
Level 9
Title "中間集合の反例：最初は非全射"

Introduction "oneToTwo は常に false を返すため true に到達しません。"

/-- 中間集合の反例：最初は非全射。 -/
Statement : ¬ Function.Surjective TextII.oneToTwo := by
  Hint "全射であると仮定します。"
  intro h
  Hint "true に到達する入力を取り出します。"
  rcases h true with ⟨a, ha⟩
  Hint "定義を展開して矛盾する等号にします。"
  change false = true at ha
  Hint "false と true の等号は成立し得ません。"
  cases ha

NewTheorem TextII.middleCompBijective

Conclusion "合成が全単射でも最初は全射とは限りません。"
