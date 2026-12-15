import Game.Topics.NaturalConstruction

open Set

World "NaturalConstruction"
Level 36
Title "正則性公理から後者の単射性を得る"

Introduction "正則性公理から後者の単射性を得る。仮定と証明目標を確認しましょう。"

/-- 正則性公理から後者の単射性を得る。 -/
Statement {U : Type*} (E : U → U → Prop) (s : U → U) (hs : TextII.SuccMapSpec E s) (hPair : TextII.PairAxiom E) (hFound : TextII.FoundationAxiom E) : Function.Injective s := by
  Hint "後者写像の単射性を二元循環の不存在に帰着します。"
  apply TextII.setSuccInjective E s hs
  Hint "任意の二つの対象を取ります。"
  intro x y
  Hint "第23回で証明した正則性の帰結を利用します。"
  exact TextII.noTwoCycle E hPair hFound x y

NewTheorem TextII.setSuccInjective

Conclusion "正則性公理から後者の単射性を得るを証明できました。"
