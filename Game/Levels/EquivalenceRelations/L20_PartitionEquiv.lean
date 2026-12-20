import Game.Topics.EquivalenceRelations

World "EquivalenceRelations"
Level 20
Title "分割から同値関係を作る"

Introduction "
第17〜19問で示した三つの性質をまとめます。`intro` で元と仮定を受け取ったら、使いたい定理には分割の証明 `hP` が必要か、集合族 P だけでよいかを確かめましょう。
"

/-- 分割から同値関係を作る。 -/
Statement {α : Type*} {P : Set (Set α)} (hP : TextII.IsPartition P) : Equivalence (TextII.sameBlock P) := by
  Hint "同値関係の三条件に分けます。"
  Hint (hidden := true) "入力例　`constructor`"
  constructor
  Hint "分割から作る関係の反射性を使います。"
  Hint (hidden := true) "入力例　`exact TextII.sameBlockRefl {hP}`"
  exact TextII.sameBlockRefl hP
  Hint "対称性を示すため、二つの元と同じブロックに入るという仮定を受け取ります。"
  Hint (hidden := true) "入力例　`intro a b hab`"
  intro a b hab
  Hint "第18問の対称性には集合族 {P} を渡します。分割の証明は必要でしたか。"
  Hint (hidden := true) "入力例　`exact TextII.sameBlockSymm {P} {a} {b} {hab}`"
  exact TextII.sameBlockSymm P a b hab
  Hint "推移性に必要な三つの元と、二組の元がそれぞれ同じブロックに入るという仮定を受け取ります。"
  Hint (hidden := true) "入力例　`intro a b c hab hbc`"
  intro a b c hab hbc
  Hint "中間の元を共有するブロックの一致には分割の条件が必要です。第19問の定理に {hP} を渡しましょう。"
  Hint (hidden := true) "入力例　`exact TextII.sameBlockTrans {hP} {a} {b} {c} {hab} {hbc}`"
  exact TextII.sameBlockTrans hP a b c hab hbc

NewTheorem TextII.sameBlockRefl TextII.sameBlockSymm TextII.sameBlockTrans

Conclusion "
### 紙の証明
全体を覆うので反射性が成り立ち、二つの所属の交換で対称性が成り立ちます。さらに中間の元を共有する二ブロックは一致するので推移性も成り立ち、同値関係を得ます。
"
