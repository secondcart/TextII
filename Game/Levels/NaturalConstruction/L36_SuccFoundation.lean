import Game.Topics.NaturalConstruction

open Set

World "NaturalConstruction"
Level 36
Title "正則性公理から後者の単射性を得る"

Introduction "正則性公理から後者の単射性を得る。仮定と証明目標を確認しましょう。"

/-- 正則性公理から後者の単射性を得る。 -/
Statement {U : Type*} (E : U → U → Prop) (s : U → U) (hs : TextII.SuccMapSpec E s) (hPair : TextII.PairAxiom E) (hFound : TextII.FoundationAxiom E) : Function.Injective s := by
  Hint "後者写像の単射性を二元循環の不存在に帰着します。"
  Hint (hidden := true) "入力例：`apply TextII.setSuccInjective E s hs`。変数名は画面に合わせてください。"
  apply TextII.setSuccInjective E s hs
  Hint "任意の二つの対象を取ります。"
  Hint (hidden := true) "入力例：`intro x y`。変数名は画面に合わせてください。"
  intro x y
  Hint "第23回で証明した正則性の帰結を利用します。"
  Hint (hidden := true) "入力例：`exact TextII.noTwoCycle E hPair hFound x y`。変数名は画面に合わせてください。"
  exact TextII.noTwoCycle E hPair hFound x y

NewTheorem TextII.setSuccInjective

Conclusion "正則性公理から後者の単射性を得るを証明できました。\n\n### 証明の流れとLeanの対応\n1. 結論を導く定理の前提を新たな目標とする。 後者写像の単射性を二元循環の不存在に帰着します。 Lean：`apply TextII.setSuccInjective E s hs`\n2. 仮定を置くか、任意の対象を固定する。 任意の二つの対象を取ります。 Lean：`intro x y`\n3. 得られた証明を現在の結論に適用する。 第23回で証明した正則性の帰結を利用します。 Lean：`exact TextII.noTwoCycle E hPair hFound x y`"
