import Game.Topics.OrderRelations

World "OrderRelations"
Level 40
Title "演習12.5-C準備：12は集合に属さない"

Introduction "上限12は元の集合の元ではありません。"

/-- 演習12.5-C準備：12は集合に属さない。表示された命題を証明してください。 -/
Statement : TextII.p12 ∉ TextII.B46 := by
  Hint "12 が B46 に属すると仮定します。"
  intro h
  Hint "12 が 4 または 6 に等しいことになります。"
  change TextII.p12 = TextII.p4 ∨ TextII.p12 = TextII.p6 at h
  Hint "二つの場合に分けます。"
  rcases h with heq | heq
  Hint "部分型の等号から自然数の値の等号を得ます。"
  have hn : (12 : ℕ) = 4 := congrArg Subtype.val heq
  Hint "12 と 4 は異なります。"
  norm_num at hn
  Hint "同じ方法で自然数の値の等号を得ます。"
  have hn : (12 : ℕ) = 6 := congrArg Subtype.val heq
  Hint "12 と 6 は異なります。"
  norm_num at hn

NewTheorem TextII.sup46

Conclusion "上限が存在しても最大元とは限りません。"
