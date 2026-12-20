import Game.Topics.OrderRelations

World "OrderRelations"
Level 40
Title "上限 12 は集合の元か"

Introduction "
上限を求めたので、次はその所属を確かめます。正の自然数どうしが等しいと仮定したとき、`congrArg Subtype.val` で何が分かりますか。
"

/-- 上限 12 は集合の元か。 -/
Statement : TextII.p12 ∉ TextII.B46 := by
  Hint "12 が `B46` に属すると仮定します。"
  Hint (hidden := true) "入力例　`intro h`"
  intro h
  Hint "12 が 4 または 6 に等しいことになります。"
  Hint (hidden := true) "入力例　`unfold TextII.B46 at {h}`"
  unfold TextII.B46 at h
  Hint "二つの場合に分けます。"
  Hint (hidden := true) "入力例　`rcases {h} with heq | heq`"
  rcases h with heq | heq
  Hint (strict := true) "部分型の等号から自然数の値の等号を得ます。"
  Hint (hidden := true) (strict := true) "入力例　`have hn : (12 : ℕ) = 4 := congrArg Subtype.val {heq}`"
  have hn : (12 : ℕ) = 4 := congrArg Subtype.val heq
  Hint "12 と 4 は異なります。"
  Hint (hidden := true) "入力例　`norm_num at {hn}`"
  norm_num at hn
  Hint (strict := true) "二番目の候補との等号にも値を取り出す関数を適用し、12 と 6 を自然数として比べましょう。"
  Hint (hidden := true) (strict := true) "入力例　`have hn : (12 : ℕ) = 6 := congrArg Subtype.val {heq}`"
  have hn : (12 : ℕ) = 6 := congrArg Subtype.val heq
  Hint "12 と 6 は異なります。"
  Hint (hidden := true) "入力例　`norm_num at {hn}`"
  norm_num at hn

NewTheorem TextII.sup46

Conclusion "
### 紙の証明
集合の元として挙げたのは 4 と 6 の二つです。もし 12 がこの集合に属せば、12 は 4 または 6 に等しいことになり、いずれも矛盾します。
"
