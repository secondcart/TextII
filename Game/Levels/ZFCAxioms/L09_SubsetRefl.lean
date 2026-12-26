import Game.Topics.ZFCAxioms

open Set

World "ZFCAxioms"
Level 9
Title "どの集合も自分の部分集合になる"

Introduction "
冪集合の準備として、第22回で使った `TextII.ObjectSubset` に戻ります。`A ⊆ A` を言うために `A ∈ A` を調べる必要はあるでしょうか。
"

/-- どの集合も自分の部分集合になる。 -/
Statement {U : Type*} (E : U → U → Prop) (A : U) : TextII.ObjectSubset E A A := by
  Hint "部分集合の条件を読み、任意の対象とその所属を受け取ります。"
  Hint (hidden := true) "入力例　`intro x hx`"
  intro x hx
  Hint "出発点と行き先が同じ集合なら、今の所属をどう使えますか。"
  Hint (hidden := true) "入力例　`exact {hx}`"
  exact hx

NewTheorem TextII.objectSubsetRefl
DisabledTheorem TextII.objectSubsetRefl

Conclusion "
### 証明を振り返る
必要なのは各 `x` についての `E x A → E x A` だけです。自己所属の有無にかかわらず、包含の反射性は成り立ちます。
"
