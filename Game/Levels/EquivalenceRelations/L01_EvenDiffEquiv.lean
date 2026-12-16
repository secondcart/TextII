import Game.Topics.EquivalenceRelations

World "EquivalenceRelations"
Level 1
Title "三つの性質から同値関係へ"

Introduction "
整数を偶奇で分けます。たとえば 1 と 5 は違う整数ですが、差は偶数です。二項関係を同値関係として扱うには、どの三つの性質をそろえればよいでしょうか。
"

/-- 三つの性質から同値関係へ。 -/
Statement : Equivalence TextII.evenDiff := by
  Hint (strict := true) "三つの性質に対応するゴールを作ります。"
  Hint (hidden := true) (strict := true) "入力例　`constructor`"
  constructor
  Hint (strict := true) "前回証明した反射性を使います。"
  Hint (hidden := true) (strict := true) "入力例　`exact TextII.evenDiffRefl`"
  exact TextII.evenDiffRefl
  Hint (strict := true) "前回証明した対称性を使います。"
  Hint (hidden := true) (strict := true) "入力例　`exact fun \{a b} hab => TextII.evenDiffSymm a b hab`"
  exact fun {a b} hab => TextII.evenDiffSymm a b hab
  Hint (strict := true) "前回証明した推移性を使います。"
  Hint (hidden := true) (strict := true) "入力例　`exact fun \{a b c} hab hbc => TextII.evenDiffTrans a b c hab hbc`"
  exact fun {a b c} hab hbc => TextII.evenDiffTrans a b c hab hbc

NewDefinition Equivalence

Conclusion "
### 紙の証明
差が 0 なら偶数です。差が 2k なら逆向きの差は −2k で、二つの差が 2k と 2l なら両端の差は 2(k+l) です。よって反射性・対称性・推移性がすべて成り立ちます。
"
