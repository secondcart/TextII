import Game.Topics.NaturalConstruction

open Set

World "NaturalConstruction"
Level 17
Title "二つの帰納的集合の共通部分"

Introduction "
二つの帰納的集合 `I` と `K` があり、どちらが大きいかは分かりません。重なった部分だけでも、0 から次々と後者へ進めますか。
"

/-- 二つの帰納的集合の共通部分。 -/
Statement {U : Type*} (z : U) (s : U → U) (I K : Set U) (hI : TextII.IsInductiveSet z s I) (hK : TextII.IsInductiveSet z s K) : TextII.IsInductiveSet z s (I ∩ K) := by
  Hint "共通部分について、初期条件と後者に関する閉性を分けます。"
  Hint (hidden := true) "入力例　`constructor`"
  constructor
  Hint "二つの帰納性の第一成分を組にします。"
  Hint (hidden := true) "入力例　`exact ⟨{hI}.1, {hK}.1⟩`"
  exact ⟨hI.1, hK.1⟩
  Hint "共通部分の元と、両方に入る証明を受け取ります。"
  Hint (hidden := true) "入力例　`intro x hx`"
  intro x hx
  Hint "所属の二つの成分に、それぞれの集合の閉性を使います。"
  Hint (hidden := true) "入力例　`exact ⟨{hI}.2 {x} {hx}.1, {hK}.2 {x} {hx}.2⟩`"
  exact ⟨hI.2 x hx.1, hK.2 x hx.2⟩

NewTheorem TextII.interInductive
DisabledTheorem TextII.interInductive

Conclusion "
### 証明を振り返る
0 は両方の集合に入ります。また、共通部分の元の後者は、両方の集合の閉性によって共通部分に残ります。よって `I ∩ K` は帰納的です。
"
