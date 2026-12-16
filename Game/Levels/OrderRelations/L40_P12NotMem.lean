import Game.Topics.OrderRelations

World "OrderRelations"
Level 40
Title "12は集合に属さない"

Introduction "
順序を「割り切る」と定めると上界は公倍数です。最小上界を調べるには、すべての公倍数を割り切るかを確認します。

上限12は元の集合の元ではありません。
"

/-- 12は集合に属さない。 -/
Statement : TextII.p12 ∉ TextII.B46 := by
  Hint (strict := true) "12 が B46 に属すると仮定します。"
  Hint (hidden := true) (strict := true) "入力例　`intro h`"
  intro h
  Hint (strict := true) "12 が 4 または 6 に等しいことになります。"
  Hint (hidden := true) (strict := true) "入力例　`unfold TextII.B46 at {h}`"
  unfold TextII.B46 at h
  Hint (strict := true) "二つの場合に分けます。"
  Hint (hidden := true) (strict := true) "入力例　`rcases {h} with heq | heq`"
  rcases h with heq | heq
  Hint (strict := true) "部分型の等号から自然数の値の等号を得ます。"
  Hint (hidden := true) (strict := true) "入力例　`have hn : (12 : ℕ) = 4 := congrArg Subtype.val {heq}`"
  have hn : (12 : ℕ) = 4 := congrArg Subtype.val heq
  Hint (strict := true) "12 と 4 は異なります。"
  Hint (hidden := true) (strict := true) "入力例　`norm_num at {hn}`"
  norm_num at hn
  Hint (strict := true) "同じ方法で自然数の値の等号を得ます。途中で使う `12 = 6` を先に示しましょう。"
  Hint (hidden := true) (strict := true) "入力例　`have hn : (12 : ℕ) = 6 := congrArg Subtype.val {heq}`"
  have hn : (12 : ℕ) = 6 := congrArg Subtype.val heq
  Hint (strict := true) "12 と 6 は異なります。"
  Hint (hidden := true) (strict := true) "入力例　`norm_num at {hn}`"
  norm_num at hn

NewTheorem TextII.sup46

Conclusion "
### 紙の証明
集合の元として挙げたのは 4 と 6 の二つです。もし 12 がこの集合に属せば、12 は 4 または 6 に等しいことになり、いずれも矛盾します。
"
