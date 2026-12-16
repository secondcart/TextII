import Game.Topics.EquivalenceRelations

World "EquivalenceRelations"
Level 2
Title "3を法とする合同：成立"

Introduction "
`modRel d m n` は m−n が d の整数倍であるという関係です。1 と 4 の順番に注意して、差を 3 倍で表す整数を探しましょう。
"

/-- 3を法とする合同：成立。 -/
Statement : TextII.modRel 3 1 4 := by
  Hint (strict := true) "合同関係を存在命題へ展開します。"
  Hint (hidden := true) (strict := true) "入力例　`unfold TextII.modRel`"
  unfold TextII.modRel
  Hint (strict := true) "1-4=3*(-1) なので -1 を選びます。"
  Hint (hidden := true) (strict := true) "入力例　`refine ⟨-1, ?_⟩`"
  refine ⟨-1, ?_⟩
  Hint (strict := true) "残る等式を計算します。"
  Hint (hidden := true) (strict := true) "入力例　`norm_num`"
  norm_num

NewDefinition TextII.modRel

Conclusion "
### 紙の証明
1−4 は −3 で、3×(−1) と書けます。したがって 1 と 4 は 3 を法として合同です。倍数を表す整数には負の数も使えます。
"
