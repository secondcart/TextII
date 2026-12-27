import Game.Topics.NaturalConstruction

open Set

World "NaturalConstruction"
Level 6
Title "1 は 2 の元"

Introduction "
`1 ∈ 2` と `1 ⊆ 2` の二つを続けて調べます。まず、2 が誰の後者かに注目すると、元を列挙せずに所属を示せますか。
"

/-- 1 は 2 の元。 -/
Statement {U : Type*} (E : U → U → Prop) (z : U) (s : U → U) (hs : TextII.SuccMapSpec E s) : E (TextII.oneOf z s) (TextII.twoOf z s) := by
  Hint "第1問の定理で 1 の後者を取ると、2 への所属が得られます。"
  Hint (hidden := true) "入力例　`exact TextII.selfMemSucc {E} {s} {hs} (TextII.oneOf {z} {s})`"
  exact TextII.selfMemSucc E s hs (TextII.oneOf z s)

NewTheorem TextII.oneMemTwo
DisabledTheorem TextII.oneMemTwo

Conclusion "
### 紙の証明
2 は 1 の後者です。どの集合も自分の後者に属するので、1 は 2 に属します。ここでは 0 の空性を使っていません。
"
