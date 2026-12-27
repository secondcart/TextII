import Game.Topics.NaturalConstruction

open Set

World "NaturalConstruction"
Level 15
Title "ω 自身は帰納的集合"

Introduction "
第13・14問の結論を並べると、第8問で定義したどの性質がそろいますか。
"

/-- ω 自身は帰納的集合。 -/
Statement {U : Type*} (z : U) (s : U → U) (I : Set U) : TextII.IsInductiveSet z s (TextII.omegaOf z s I) := by
  Hint "`TextII.IsInductiveSet` の二つの条件に分けます。"
  Hint (hidden := true) "入力例　`constructor`"
  constructor
  Hint "0 については第13問を使います。"
  Hint (hidden := true) "入力例　`exact TextII.omegaZero {z} {s} {I}`"
  exact TextII.omegaZero z s I
  Hint "閉性を示すために、元と ω への所属を仮定します。"
  Hint (hidden := true) "入力例　`intro x hx`"
  intro x hx
  Hint "この元を一つ先へ進めるには、第14問が使えます。"
  Hint (hidden := true) "入力例　`exact TextII.omegaSucc {z} {s} {I} {x} {hx}`"
  exact TextII.omegaSucc z s I x hx

NewTheorem TextII.omegaInductive
DisabledTheorem TextII.omegaInductive

Conclusion "
### 証明を振り返る
0 が ω に入り、ω の元の後者も ω に入ります。この二条件をまとめたものが、ω 自身の帰納性です。
"
