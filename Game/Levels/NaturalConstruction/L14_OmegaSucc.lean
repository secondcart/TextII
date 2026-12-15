import Game.Topics.NaturalConstruction

open Set

World "NaturalConstruction"
Level 14
Title "ω は後者について閉じている"

Introduction "ω は後者について閉じている。仮定と証明目標を確認しましょう。"

/-- ω は後者について閉じている。 -/
Statement {U : Type*} (z : U) (s : U → U) (I : Set U) (x : U) (hx : x ∈ TextII.omegaOf z s I) : s x ∈ TextII.omegaOf z s I := by
  Hint "全候補に後者が属することを示します。"
  apply (TextII.memOmega z s I (s x)).mpr
  Hint "任意の帰納的部分集合を取ります。"
  intro J hJI hJ
  Hint "共通部分の元は J にも属します。"
  have hxJ : x ∈ J := (TextII.memOmega z s I x).mp hx J hJI hJ
  Hint "J の帰納性を利用します。"
  exact hJ.2 x hxJ

NewTheorem TextII.omegaZero

Conclusion "ω は後者について閉じているを証明できました。"
