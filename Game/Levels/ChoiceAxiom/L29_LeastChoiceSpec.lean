import Game.Topics.ChoiceAxiom

open Set

World "ChoiceAxiom"
Level 29
Title "最小元を選んだときに得られる二つの性質"

Introduction "
第13問の自然数で使った最小元の考え方を、任意の関係 `r` に移します。`A i` の最小元を取ったとき、同時にどんな二つの情報が得られますか。

`hw (A i) (hA i)` は最小元の存在を保証します。`TextII.leastChoice` は、この存在証明に `Classical.choose` を使って値を定めた関数です。
"

/-- 最小元を選んだときに得られる二つの性質。 -/
Statement {ι α : Type*} (r : α → α → Prop) (hw : TextII.HasLeastMembers r) (A : ι → Set α) (hA : ∀ i, (A i).Nonempty) (i : ι) : TextII.leastChoice r hw A hA i ∈ A i ∧ ∀ x ∈ A i, r (TextII.leastChoice r hw A hA i) x := by
  Hint "`{hw}` を `{A} {i}` とその非空性に適用し、選んだ証人の性質を `Classical.choose_spec` で取り出します。"
  Hint (hidden := true) "入力例　`exact Classical.choose_spec ({hw} ({A} {i}) ({hA} {i}))`"
  exact Classical.choose_spec (hw (A i) (hA i))

NewDefinition TextII.leastChoice
NewTheorem TextII.leastChoiceSpec
DisabledTheorem TextII.leastChoiceSpec

Conclusion "
### 証明を振り返る
`Classical.choose_spec` から、選んだ値が `A i` に入ることと、どの `x ∈ A i` に対しても選んだ値 `m` が `r m x` を満たすことを得ました。`hw` だけでは最小元の一意性までは言えません。
"
