import Game.Topics.NaturalConstruction

open Set

World "NaturalConstruction"
Level 13
Title "ω は 0 を含む"

Introduction "
第12問の共通部分を取るとき、0 を含まない候補が一つでもあるでしょうか。各候補について何を仮定できるかに注目します。
"

/-- ω は 0 を含む。 -/
Statement {U : Type*} (z : U) (s : U → U) (I : Set U) : z ∈ TextII.omegaOf z s I := by
  Hint "第12問の同値で、0 がすべての候補に入ることを示す形にします。"
  Hint (hidden := true) "入力例　`apply (TextII.memOmega {z} {s} {I} {z}).mpr`"
  apply (TextII.memOmega z s I z).mpr
  Hint "集合、その包含、帰納性を順に受け取ります。"
  Hint (hidden := true) "入力例　`intro J hJI hJ`"
  intro J hJI hJ
  Hint "帰納性を表す仮定のどちらの成分が 0 の所属ですか。"
  Hint (hidden := true) "入力例　`exact {hJ}.1`"
  exact hJ.1

NewTheorem TextII.omegaZero
DisabledTheorem TextII.omegaZero

Conclusion "
### 証明を振り返る
候補はすべて帰納的なので、必ず `z` を含みます。よってその共通部分 ω にも `z` が入ります。この段階では `I` 自身の帰納性は使いません。
"
