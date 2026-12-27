import Game.Topics.NumberConstruction

open Set

World "NumberConstruction"
Level 46
Title "有理数の切断：全体ではない"

Introduction "
第45問では境界より小さい数を取りました。集合が有理数全体ではないことを示すには、どんな元が一つあれば十分でしょうか。
"

/-- 有理数の切断：全体ではない。 -/
Statement (r : ℚ) : ∃ x : ℚ, x ∉ TextII.rationalCut r := by
  Hint "`q < r` を満たさない有理数を選びましょう。境界を含むかどうかが手掛かりです。"
  Hint (hidden := true) "入力例　`refine ⟨{r}, ?_⟩`"
  refine ⟨r, ?_⟩
  Hint "選んだ元が入ると、自分自身より小さいことになります。"
  Hint (hidden := true) "入力例　`exact lt_irrefl {r}`"
  exact lt_irrefl r

NewTheorem TextII.rationalCutNonempty

Conclusion "
### 証明を振り返る
端点 r 自身が入るには r < r が必要です。これは成り立たないので、r は集合の外にあります。
"
