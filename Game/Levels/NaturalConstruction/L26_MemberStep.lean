import Game.Topics.NaturalConstruction

open Set

World "NaturalConstruction"
Level 26
Title "後者の元も ω に属する"

Introduction "
自然数を集合として作ったので、その中の元がどこに属するかを考えられます。後者の元を、前からあった元と今回加えた元に分けて考えてください。

元の集合の元か元の集合自身かに分けます。
"

/-- 後者の元も ω に属する。 -/
Statement {U : Type*} (E : U → U → Prop) (z : U) (s : U → U) (I : Set U) (hs : TextII.SuccMapSpec E s) (n : U) (hn : n ∈ TextII.omegaOf z s I) (ih : ∀ x : U, E x n → x ∈ TextII.omegaOf z s I) : ∀ x : U, E x (s n) → x ∈ TextII.omegaOf z s I := by
  Hint (strict := true) "後者の任意の元を取ります。"
  Hint (hidden := true) (strict := true) "入力例　`intro x hx`"
  intro x hx
  Hint (strict := true) "元の集合の元か元の集合自身かに分けます。"
  Hint (hidden := true) (strict := true) "入力例　`rcases ({hs} {n} {x}).mp {hx} with hm | heq`"
  rcases (hs n x).mp hx with hm | heq
  Hint (strict := true) "元の集合の元の場合は帰納法の仮定を使います。"
  Hint (hidden := true) (strict := true) "入力例　`exact {ih} {x} {hm}`"
  exact ih x hm
  Hint (strict := true) "集合自身に等しい場合は {n} に置き換えます。"
  Hint (hidden := true) (strict := true) "入力例　`rw [{heq}]`"
  rw [heq]
  Hint (strict := true) "{n} は ω に属すると仮定されています。"
  Hint (hidden := true) (strict := true) "入力例　`exact {hn}`"
  exact hn

NewTheorem TextII.omegaMembersBase

Conclusion "
### 紙の証明
s(n) の元 x は、もともと n に入っていた元か、後から加えた n 自身のいずれかである。前者なら帰納法の仮定から x は ω に入る。後者なら n 自身が ω に入るという前提を使う。
"
