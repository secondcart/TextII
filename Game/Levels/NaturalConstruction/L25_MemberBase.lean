import Game.Topics.NaturalConstruction

open Set

World "NaturalConstruction"
Level 25
Title "帰納法の基底で 0 の元を調べる"

Introduction "
自然数の元も自然数になるでしょうか。第24問の帰納法を使うために、まず `n = z` のとき「`n` の元はすべて ω に属する」と言える理由を考えます。
"

/-- 帰納法の基底で 0 の元を調べる。 -/
Statement {U : Type*} (E : U → U → Prop) (z : U) (s : U → U) (I : Set U) (hz : TextII.EmptySpec E z) : ∀ x : U, E x z → x ∈ TextII.omegaOf z s I := by
  Hint "任意の対象と、それが 0 の元だという仮定を受け取ります。"
  Hint (hidden := true) "入力例　`intro x hx`"
  intro x hx
  Hint "空性 `{hz}` と今の仮定から矛盾を作り、`False.elim` を使います。"
  Hint (hidden := true) "入力例　`exact False.elim ({hz} {x} {hx})`"
  exact False.elim (hz x hx)

NewTheorem TextII.omegaMembersBase
DisabledTheorem TextII.omegaMembersBase

Conclusion "
### 紙の証明
`x` が 0 の元だと仮定します。これは `hz` が表す空性に反します。したがって 0 の元でありながら ω に入らない対象はなく、求める含意が成り立ちます。
"
