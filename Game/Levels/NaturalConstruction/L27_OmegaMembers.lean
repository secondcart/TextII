import Game.Topics.NaturalConstruction

open Set

World "NaturalConstruction"
Level 27
Title "自然数の元は自然数"

Introduction "
第24問の帰納原理に、第25・26問の二つの証明をどう渡しますか。帰納するのは、元 `x` を含む側の自然数 `n` です。

`fun n => ∀ x : U, E x n → x ∈ TextII.omegaOf z s I` は、各 `n` に「その元はすべて ω に属する」という命題を対応させます。
"

/-- 自然数の元は自然数。 -/
Statement {U : Type*} (E : U → U → Prop) (z : U) (s : U → U) (I : Set U) (hI : TextII.IsInductiveSet z s I) (hz : TextII.EmptySpec E z) (hs : TextII.SuccMapSpec E s) : ∀ n ∈ TextII.omegaOf z s I, ∀ x : U, E x n → x ∈ TextII.omegaOf z s I := by
  Hint "第24問で導いた `TextII.omegaInduction` に、各対象の元についての性質を指定します。"
  Hint (hidden := true) "入力例　`apply TextII.omegaInduction {z} {s} {I} {hI} (fun n => ∀ x : {U}, {E} x n → x ∈ TextII.omegaOf {z} {s} {I})`"
  apply TextII.omegaInduction z s I hI (fun n => ∀ x : U, E x n → x ∈ TextII.omegaOf z s I)
  Hint "0 の元についての含意を第25問の定理で示します。"
  Hint (hidden := true) "入力例　`exact TextII.omegaMembersBase {E} {z} {s} {I} {hz}`"
  exact TextII.omegaMembersBase E z s I hz
  Hint "第26問の定理は後者について必要な帰納段階を与えます。"
  Hint (hidden := true) "入力例　`exact TextII.omegaMembersStep {E} {z} {s} {I} {hs}`"
  exact TextII.omegaMembersStep E z s I hs

NewTheorem TextII.omegaMembers
DisabledTheorem TextII.omegaMembers

Conclusion "
### 紙の証明
0 には元がないので、基底は第25問のとおりです。`n` の元がすべて ω に入れば、`s n` で加わる `n` 自身も ω に入るので、第26問の帰納段階が成り立ちます。第24問により、どの自然数についてもその元は自然数です。
"
