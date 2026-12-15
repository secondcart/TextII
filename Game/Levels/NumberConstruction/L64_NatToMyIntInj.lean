import Game.Topics.NumberConstruction

open Set

World "NumberConstruction"
Level 64
Title "自然数から自作整数への単射"

Introduction "自然数から自作整数への単射。定義と既習の定理を一つずつ使いましょう。"

/-- 自然数から自作整数への単射。 -/
Statement : Function.Injective TextII.natToMyInt := by
  Hint "二つの像の等号を仮定します。"
  intro n m h
  Hint "同値関係に戻します。"
  have hr := TextII.intRelOfMkEq (n, 0) (m, 0) h
  Hint "自然数の等式を展開します。"
  change n + 0 = 0 + m at hr
  Hint "結論を得ます。"
  omega

NewDefinition TextII.natToMyInt
NewTheorem TextII.sqrtCutNoSup

Conclusion "この問題をクリアしました。次の問題へ進みましょう。"
