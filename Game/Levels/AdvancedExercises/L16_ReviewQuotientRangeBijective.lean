import Game.Topics.AdvancedExercises

open Set

World "AdvancedExercises"
Level 16
Title "商型から像への全単射"

Introduction "
第14・15問のどちらが「一つの値に二つの類が対応しない」ことを、どちらが「すべての値に届く」ことを保証していますか。

第16回の結論を直接使わず、今回の二つの判定条件から得た結果を組み合わせましょう。
"

/-- 商型から像への全単射。 -/
Statement {α β : Type*} (f : α → β) : Function.Bijective (TextII.quotientToRange f) := by
  Hint "`Function.Bijective` の二つの条件を別々のゴールにします。"
  Hint (hidden := true) "入力例　`constructor`"
  constructor
  Hint "同じ値に移る類が一致することを第14問で示しました。"
  Hint (hidden := true) "入力例　`exact TextII.reviewQuotientRangeInj {f}`"
  exact TextII.reviewQuotientRangeInj f
  Hint "像の各元に届く類があることは第15問の結果です。"
  Hint (hidden := true) "入力例　`exact TextII.reviewQuotientRangeSurj {f}`"
  exact TextII.reviewQuotientRangeSurj f

NewTheorem TextII.reviewQuotientRangeSurj
DisabledTheorem TextII.quotientToRangeBijective TextII.quotientToRangeInjective TextII.quotientToRangeSurjective

Conclusion "
### 紙の証明
第14問の単射性により、像の元に対応する類は高々一つです。第15問の全射性により、そのような類が少なくとも一つあります。したがって各値にはちょうど一つの類が対応します。
"
