import Game.Topics.EquivalenceRelations

World "EquivalenceRelations"
Level 1
Title "三つの性質から同値関係へ"

Introduction "
第10回の最後に、差が偶数となる関係の反射性・対称性・推移性を示しました。この三つを備えた関係を**同値関係**といいます。Lean では `Equivalence R` と書き、`constructor` で三つの性質に分けます。

対称性のゴールは `∀ {x y : ℤ}, TextII.evenDiff x y → TextII.evenDiff y x` です。波括弧の中は、定理を使うときに Lean が関係の証明から推論できる引数です。証明するときは `intro a b hab` で二つの整数と仮定を受け取れます。推移性では、いくつの整数と仮定を受け取るでしょうか。
"

/-- 三つの性質から同値関係へ。 -/
Statement : Equivalence TextII.evenDiff := by
  Hint "三つの性質に対応するゴールを作ります。"
  Hint (hidden := true) "入力例　`constructor`"
  constructor
  Hint "第10回第23問の `TextII.evenDiffRefl` が反射性を与えます。"
  Hint (hidden := true) "入力例　`exact TextII.evenDiffRefl`"
  exact TextII.evenDiffRefl
  Hint "対称性のゴールです。波括弧の中の二つの整数と、一方向の関係を受け取りましょう。"
  Hint (hidden := true) "入力例　`intro a b hab`"
  intro a b hab
  Hint "第10回第24問の `TextII.evenDiffSymm` に {a}、{b} と仮定 {hab} を渡し、順序を入れ替えます。"
  Hint (hidden := true) "入力例　`exact TextII.evenDiffSymm {a} {b} {hab}`"
  exact TextII.evenDiffSymm a b hab
  Hint "推移性では三つの整数と、隣り合う二つの関係を仮定します。"
  Hint (hidden := true) "入力例　`intro a b c hab hbc`"
  intro a b c hab hbc
  Hint "第10回第26問の `TextII.evenDiffTrans` で、中間の {b} を介して二つの関係をつなぎましょう。"
  Hint (hidden := true) "入力例　`exact TextII.evenDiffTrans {a} {b} {c} {hab} {hbc}`"
  exact TextII.evenDiffTrans a b c hab hbc

NewDefinition Equivalence

Conclusion "
### 紙の証明
自分自身との差は 0 です。差が 2k なら逆向きの差は 2(−k) で、二つの差が 2k と 2l なら両端の差は 2(k+l) です。したがって反射性・対称性・推移性がそろい、差が偶数となる関係は同値関係です。
"
