import Game.Topics.NumberConstruction

open Set

World "NumberConstruction"
Level 21
Title "有理数の関係：非零分母による消去"

Introduction "有理数の関係：非零分母による消去。定義と既習の定理を一つずつ使いましょう。"

/-- 有理数の関係：非零分母による消去。 -/
Statement (p q r : TextII.RatPair) (hp : TextII.ratRel p q) (hq : TextII.ratRel q r) : TextII.ratRel p r := by
  Hint "第一の交差積です。"
  change p.1 * q.2.val = p.2.val * q.1 at hp
  Hint "第二の交差積です。"
  change q.1 * r.2.val = q.2.val * r.1 at hq
  Hint "示すべき等式を明示します。"
  change p.1 * r.2.val = p.2.val * r.1
  Hint "中間の分母は非零です。右から掛けた等式に帰着させます。"
  apply mul_right_cancel₀ q.2.property
  Hint "第一の等式に r の分母、第二の等式に p の分母を掛けて加えます。"
  linear_combination r.2.val * hp + p.2.val * hq

NewTheorem TextII.ratRelSymm mul_right_cancel₀

Conclusion "この問題をクリアしました。次の問題へ進みましょう。"
