import Game.Topics.CantorTheorem

open Set

universe cantorU

World "CantorTheorem"
Level 19
Title "冪集合をもう一度取ると濃度は増える"

Introduction "
一つの部分集合を一つの元と見たら、第13問の対角線論法をもう一度使えるでしょうか。

`Set (Set α)` の元は、`α` の部分集合を集めた族です。
"

/-- 冪集合をもう一度取ると濃度は増える。 -/
Statement (α : Type*) : TextII.SizeLT (Set α) (Set (Set α)) := by
  Hint "二つの型のうち、どちらを出発点にすれば、もう一方がその冪集合になりますか。"
  Hint (hidden := true) "入力例　`exact TextII.cantorStrict (Set {α})`"
  exact TextII.cantorStrict (Set α)

Conclusion "
### 証明を振り返る
`Set α` も一つの型なので、これを第13問の出発点にできます。すべての部分集合を並べるよりも、部分集合の族をすべて並べるほうが大きな濃度を要します。
"
