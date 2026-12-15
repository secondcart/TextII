import Game.Topics.NumberConstruction

open Set

World "NumberConstruction"
Level 19
Title "有理数の関係：反射性"

Introduction "有理数の関係：反射性。定義と既習の定理を一つずつ使いましょう。"

/-- 有理数の関係：反射性。 -/
Statement (p : TextII.RatPair) : TextII.ratRel p p := by
  Hint "交差積の等式に変換します。"
  change p.1 * p.2.val = p.2.val * p.1
  Hint "乗法の交換法則です。"
  ring

NewDefinition TextII.ratRel
NewTheorem TextII.fracDen

Conclusion "この問題をクリアしました。次の問題へ進みましょう。"
