import Game.Topics.EquivalenceRelations

World "EquivalenceRelations"
Level 20
Title "分割から同値関係を作る"

Introduction "
同じブロックに属するという関係について、反射性、対称性、推移性をまとめます。どの性質が分割のどの条件を使ったかを振り返りましょう。
"

/-- 分割から同値関係を作る。 -/
Statement {α : Type*} {P : Set (Set α)} (hP : TextII.IsPartition P) : Equivalence (TextII.sameBlock P) := by
  Hint (strict := true) "同値関係の三条件に分けます。"
  Hint (hidden := true) (strict := true) "入力例　`constructor`"
  constructor
  Hint (strict := true) "分割から作る関係の反射性を使います。"
  Hint (hidden := true) (strict := true) "入力例　`exact TextII.sameBlockRefl {hP}`"
  exact TextII.sameBlockRefl hP
  Hint (strict := true) "同じブロックに属する関係の対称性を使います。"
  Hint (hidden := true) (strict := true) "入力例　`exact fun \{a b} hab => TextII.sameBlockSymm {P} a b hab`"
  exact fun {a b} hab => TextII.sameBlockSymm P a b hab
  Hint (strict := true) "分割の第二条件に基づく推移性を使います。"
  Hint (hidden := true) (strict := true) "入力例　`exact fun \{a b c} hab hbc => TextII.sameBlockTrans {hP} a b c hab hbc`"
  exact fun {a b c} hab hbc => TextII.sameBlockTrans hP a b c hab hbc

NewTheorem TextII.sameBlockRefl TextII.sameBlockSymm TextII.sameBlockTrans

Conclusion "
### 紙の証明
全体を覆うので反射性が成り立ち、二つの所属の交換で対称性が成り立ちます。さらに中間の元を共有する二ブロックは一致するので推移性も成り立ち、同値関係を得ます。
"
