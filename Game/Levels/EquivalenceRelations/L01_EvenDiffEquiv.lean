import Game.Topics.EquivalenceRelations

World "EquivalenceRelations"
Level 1
Title "前回の復習：三つの性質から同値関係へ"

Introduction "同値関係には反射性・対称性・推移性が必要です。反対称性は要求しません。前回の演習10.2の三つの証明を Equivalence という構造にまとめます。"

/-- 前回の復習：三つの性質から同値関係へ。表示された命題を証明してください。 -/
Statement : Equivalence TextII.evenDiff := by
  Hint "三つの性質に対応するゴールを作ります。"
  constructor
  Hint "前回証明した反射性を使います。"
  exact TextII.evenDiffRefl
  Hint "前回証明した対称性を使います。"
  exact fun {a b} hab => TextII.evenDiffSymm a b hab
  Hint "前回証明した推移性を使います。"
  exact fun {a b c} hab hbc => TextII.evenDiffTrans a b c hab hbc

NewDefinition Equivalence

Conclusion "異なる整数でも差が偶数なら同値です。等号とは区別しましょう。"
