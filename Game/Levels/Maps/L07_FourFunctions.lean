import Game.Topics.Maps

World "Maps"
Level 7
Title "二元集合間の写像は四つ"

Introduction "二つの入力の出力はそれぞれ0または1です。組合せは (0,0)、(0,1)、(1,0)、(1,1) の四つです。"

/-- 二元集合間の写像は四つ。表示された命題を証明してください。 -/
Statement : Fintype.card (Fin 2 → Fin 2) = 4 := by
  Hint "先ほどの一般公式に2と2を与えます。2の二乗は計算すると4です。"
  exact TextII.finiteMapCard 2 2

NewTheorem TextII.finiteMapCard

Conclusion "具体的な場合にも一般定理を使えます。"
