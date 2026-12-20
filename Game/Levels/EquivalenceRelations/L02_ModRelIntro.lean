import Game.Topics.EquivalenceRelations

World "EquivalenceRelations"
Level 2
Title "3を法とする合同：成立"

Introduction "
`TextII.modRel d m n` は、差 `m - n` が d の整数倍になるという関係です。これを「m と n は d を法として合同」と読みます。1 と 4 をこの順に比べ、差を 3 の整数倍で表しましょう。
"

/-- 3を法とする合同：成立。 -/
Statement : TextII.modRel 3 1 4 := by
  Hint "合同関係を存在命題へ展開します。"
  Hint (hidden := true) "入力例　`unfold TextII.modRel`"
  unfold TextII.modRel
  Hint "1 − 4 は 3 の何倍ですか。差を取る順序を確かめて、整数の証人を選びましょう。"
  Hint (hidden := true) "入力例　`refine ⟨-1, ?_⟩`"
  refine ⟨-1, ?_⟩
  Hint "残る等式を計算します。"
  Hint (hidden := true) "入力例　`norm_num`"
  norm_num

NewDefinition TextII.modRel

Conclusion "
### 紙の証明
1−4 は −3 で、3×(−1) と書けます。したがって 1 と 4 は 3 を法として合同です。倍数を表す整数には負の数も使えます。
"
