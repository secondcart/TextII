import Game.Topics.NaturalConstruction

open Set

World "NaturalConstruction"
Level 27
Title "自然数の元は自然数"

Introduction "
通常の Nat に対する induction ではなく、先ほど最小性から導いた帰納原理を使います。
"

/-- 自然数の元は自然数。 -/
Statement {U : Type*} (E : U → U → Prop) (z : U) (s : U → U) (I : Set U) (hI : TextII.IsInductiveSet z s I) (hz : TextII.EmptySpec E z) (hs : TextII.SuccMapSpec E s) : ∀ n ∈ TextII.omegaOf z s I, ∀ x : U, E x n → x ∈ TextII.omegaOf z s I := by
  Hint (strict := true) "自分で導いた帰納原理を適用します。性質 P は n の元が全て ω に属することです。"
  Hint (hidden := true) (strict := true) "入力例　`apply TextII.omegaInduction {z} {s} {I} {hI} (fun n => ∀ x : {U}, {E} x n → x ∈ TextII.omegaOf {z} {s} {I})`"
  apply TextII.omegaInduction z s I hI (fun n => ∀ x : U, E x n → x ∈ TextII.omegaOf z s I)
  Hint (strict := true) "目標は `∀ (x : {U}), {E} x {z} → x ∈ TextII.omegaOf {z} {s} {I}` です。基底段階です。"
  Hint (hidden := true) (strict := true) "入力例　`exact TextII.omegaMembersBase {E} {z} {s} {I} {hz}`"
  exact TextII.omegaMembersBase E z s I hz
  Hint (strict := true) "帰納段階です。"
  Hint (hidden := true) (strict := true) "入力例　`exact TextII.omegaMembersStep {E} {z} {s} {I} {hs}`"
  exact TextII.omegaMembersStep E z s I hs

NewTheorem TextII.omegaMembersStep

Conclusion "
### 紙の証明
「その元はすべて ω に属する」という性質について帰納する。0 には元がなく、後者では元が一つ増えるだけで、その新しい元も自然数である。したがってすべての自然数がこの性質を持つ。
"
