import Game.Topics.NaturalConstruction

open Set

World "NaturalConstruction"
Level 18
Title "共通部分を I の中で見る"

Introduction "
第17問の `I ∩ K` を ω の候補にするには、帰納性のほかに何を示す必要がありますか。ここでは帰納性をいったん外して考えます。
"

/-- 共通部分を I の中で見る。 -/
Statement {U : Type*} (I K : Set U) : I ∩ K ⊆ I := by
  Hint "包含を示すために、共通部分の元とその所属を受け取ります。"
  Hint (hidden := true) "入力例　`intro x hx`"
  intro x hx
  Hint "二つの所属のどちらが `{I}` への所属ですか。"
  Hint (hidden := true) "入力例　`exact {hx}.1`"
  exact hx.1

NewTheorem TextII.natInterSubset
DisabledTheorem TextII.natInterSubset

Conclusion "
### 紙の証明
`x ∈ I ∩ K` とすると、`x ∈ I` と `x ∈ K` がともに成り立ちます。最初の条件を取り出せば `x ∈ I` です。したがって `I ∩ K ⊆ I` です。
"
