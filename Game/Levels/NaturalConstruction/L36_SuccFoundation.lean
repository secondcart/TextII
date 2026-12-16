import Game.Topics.NaturalConstruction

open Set

World "NaturalConstruction"
Level 36
Title "正則性公理から後者の単射性を得る"

Introduction "
後者の等式から元の等式を導きます。元が異なると仮定したまま、どちらの元も相手の後者に入るという条件を使ってみましょう。

後者写像の単射性を二元循環の不存在に帰着します。
"

/-- 正則性公理から後者の単射性を得る。 -/
Statement {U : Type*} (E : U → U → Prop) (s : U → U) (hs : TextII.SuccMapSpec E s) (hPair : TextII.PairAxiom E) (hFound : TextII.FoundationAxiom E) : Function.Injective s := by
  Hint (strict := true) "後者写像の単射性を二元循環の不存在に帰着します。"
  Hint (hidden := true) (strict := true) "入力例　`apply TextII.setSuccInjective {E} {s} {hs}`"
  apply TextII.setSuccInjective E s hs
  Hint (strict := true) "任意の二つの対象を取ります。"
  Hint (hidden := true) (strict := true) "入力例　`intro x y`"
  intro x y
  Hint (strict := true) "第23回で証明した正則性の帰結を利用します。"
  Hint (hidden := true) (strict := true) "入力例　`exact TextII.noTwoCycle {E} {hPair} {hFound} {x} {y}`"
  exact TextII.noTwoCycle E hPair hFound x y

NewTheorem TextII.setSuccInjective

Conclusion "
### 証明を振り返る
対の公理と正則性から二元循環を排除できます。これを後者の単射性の証明に使うと、循環の禁止を別に仮定する必要がなくなります。
"
