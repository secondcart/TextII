import Game.Topics.NaturalConstruction

open Set

World "NaturalConstruction"
Level 25
Title "0 の元はすべて ω に属する"

Introduction "
自然数を集合として作ったので、その中の元がどこに属するかを考えられます。後者の元を、前からあった元と今回加えた元に分けて考えてください。

ここで示すのは `∀ (x : U), E x z → x ∈ TextII.omegaOf z s I` です。
"

/-- 0 の元はすべて ω に属する。 -/
Statement {U : Type*} (E : U → U → Prop) (z : U) (s : U → U) (I : Set U) (hz : TextII.EmptySpec E z) : ∀ x : U, E x z → x ∈ TextII.omegaOf z s I := by
  Hint (strict := true) "0 の元を取ると仮定します。"
  Hint (hidden := true) (strict := true) "入力例　`intro x hx`"
  intro x hx
  Hint (strict := true) "0 には元がないので矛盾から結論が従います。"
  Hint (hidden := true) (strict := true) "入力例　`exact False.elim ({hz} {x} {hx})`"
  exact False.elim (hz x hx)

NewTheorem TextII.omegaInduction

Conclusion "
### 紙の証明
0 は空集合だからその元 x を仮定した時点で矛盾する。したがって 0 の元でありながら ω に属さない例はない。これで 0 について求める全称命題が成立する。
"
