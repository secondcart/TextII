import Game.Topics.EquivalenceRelations

World "EquivalenceRelations"
Level 20
Title "定理11.6後半：分割から同値関係を作る"

Introduction "分割から作った関係の三つの性質をまとめます。空でない条件はこの方向では直接不要ですが、分割の復元に必要です。"

/-- 定理11.6後半：分割から同値関係を作る。表示された命題を証明してください。 -/
Statement {α : Type*} {P : Set (Set α)} (hP : TextII.IsPartition P) : Equivalence (TextII.sameBlock P) := by
  Hint "同値関係の三条件に分けます。"
  Hint (hidden := true) "入力例：`constructor`。変数名は画面に合わせてください。"
  constructor
  Hint "分割から作る関係の反射性を使います。"
  Hint (hidden := true) "入力例：`exact TextII.sameBlockRefl hP`。変数名は画面に合わせてください。"
  exact TextII.sameBlockRefl hP
  Hint "同じブロックに属する関係の対称性を使います。"
  Hint (hidden := true) "入力例：`exact fun \\{a b} hab => TextII.sameBlockSymm P a b hab`。変数名は画面に合わせてください。"
  exact fun {a b} hab => TextII.sameBlockSymm P a b hab
  Hint "分割の第二条件に基づく推移性を使います。"
  Hint (hidden := true) "入力例：`exact fun \\{a b c} hab hbc => TextII.sameBlockTrans hP a b c hab hbc`。変数名は画面に合わせてください。"
  exact fun {a b c} hab hbc => TextII.sameBlockTrans hP a b c hab hbc

NewTheorem TextII.sameBlockRefl TextII.sameBlockSymm TextII.sameBlockTrans

Conclusion "同値関係と分割の二方向の構成ができました。\n\n### 証明の流れとLeanの対応\n1. 結論を構成する条件を個別に示す。 同値関係の三条件に分けます。 Lean：`constructor`\n2. 得られた証明を現在の結論に適用する。 分割から作る関係の反射性を使います。 Lean：`exact TextII.sameBlockRefl hP`\n3. 得られた証明を現在の結論に適用する。 同じブロックに属する関係の対称性を使います。 Lean：`exact fun {a b} hab => TextII.sameBlockSymm P a b hab`\n4. 得られた証明を現在の結論に適用する。 分割の第二条件に基づく推移性を使います。 Lean：`exact fun {a b c} hab hbc => TextII.sameBlockTrans hP a b c hab hbc`"
