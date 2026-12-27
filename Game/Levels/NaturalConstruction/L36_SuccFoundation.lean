import Game.Topics.NaturalConstruction

open Set

World "NaturalConstruction"
Level 36
Title "対の公理と正則性から後者の単射性へ"

Introduction "
第35問で仮定した二元循環の禁止は、どこから得られるでしょうか。第23回第28問では二つの対象を一つの対に集め、正則性を使いました。
"

/-- 対の公理と正則性から後者の単射性へ。 -/
Statement {U : Type*} (E : U → U → Prop) (s : U → U) (hs : TextII.SuccMapSpec E s) (hPair : TextII.PairAxiom E) (hFound : TextII.FoundationAxiom E) : Function.Injective s := by
  Hint "第35問の `TextII.setSuccInjective` に、後者の条件までを渡します。"
  Hint (hidden := true) "入力例　`apply TextII.setSuccInjective {E} {s} {hs}`"
  apply TextII.setSuccInjective E s hs
  Hint "二元循環の有無を調べる対象を二つ受け取ります。"
  Hint (hidden := true) "入力例　`intro x y`"
  intro x y
  Hint "第23回第28問の `TextII.noTwoCycle` に対と正則性の仮定を渡します。"
  Hint (hidden := true) "入力例　`exact TextII.noTwoCycle {E} {hPair} {hFound} {x} {y}`"
  exact TextII.noTwoCycle E hPair hFound x y

NewTheorem TextII.succInjectiveOfFoundation
DisabledTheorem TextII.succInjectiveOfFoundation

Conclusion "
### 証明を振り返る
第23回第28問で、対の公理と正則性公理から二元循環が起きないことを導きました。それを第35問に渡せば後者の単射性が従います。正則性を使うのは循環を排除するところです。
"
