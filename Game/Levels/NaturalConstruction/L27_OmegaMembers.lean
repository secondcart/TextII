import Game.Topics.NaturalConstruction

open Set

World "NaturalConstruction"
Level 27
Title "演習25.1(4)：自然数の元は自然数"

Introduction "通常の Nat に対する induction ではなく、先ほど最小性から導いた帰納原理を使います。"

/-- 演習25.1(4)：自然数の元は自然数。 -/
Statement {U : Type*} (E : U → U → Prop) (z : U) (s : U → U) (I : Set U) (hI : TextII.IsInductiveSet z s I) (hz : TextII.EmptySpec E z) (hs : TextII.SuccMapSpec E s) : ∀ n ∈ TextII.omegaOf z s I, ∀ x : U, E x n → x ∈ TextII.omegaOf z s I := by
  Hint "自分で導いた帰納原理を適用します。性質 P は n の元が全て ω に属することです。"
  apply TextII.omegaInduction z s I hI (fun n => ∀ x : U, E x n → x ∈ TextII.omegaOf z s I)
  Hint "基底段階です。"
  exact TextII.omegaMembersBase E z s I hz
  Hint "帰納段階です。"
  exact TextII.omegaMembersStep E z s I hs

NewTheorem TextII.omegaMembersStep

Conclusion "演習25.1(4)：自然数の元は自然数を証明できました。"
