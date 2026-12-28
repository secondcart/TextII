import Game.Topics.AdvancedExercises

open Set

World "AdvancedExercises"
Level 15
Title "全射の条件を商集合から像への写像に使う"

Introduction "
第14問と同じ写像の全射性を、第11問でどの写像の全射性に帰着できるでしょうか。

終域を `Set.range f` に絞ったことがここで効きます。第16回の商集合上の全射性は使わずに進めましょう。
"

/-- 全射の条件を商集合から像への写像に使う。 -/
Statement {α β : Type*} (f : α → β) : Function.Surjective (TextII.quotientToRange f) := by
  Hint "`TextII.descendSurjIff` を第14問と同じ関係と写像に使い、商型を通す前の目標に戻しましょう。"
  Hint (hidden := true) "入力例　`apply (TextII.descendSurjIff (TextII.fiberSetoid {f}) (TextII.toRange {f}) (TextII.toRangeRespect {f})).mpr`"
  apply (TextII.descendSurjIff (TextII.fiberSetoid f) (TextII.toRange f) (TextII.toRangeRespect f)).mpr
  Hint "`TextII.toRange` の全射性を述べる第16回の定理を探しましょう。"
  Hint (hidden := true) "入力例　`exact TextII.toRangeSurjective {f}`"
  exact TextII.toRangeSurjective f

NewTheorem TextII.reviewQuotientRangeInj
DisabledTheorem TextII.quotientToRangeSurjective TextII.quotientToRangeBijective

Conclusion "
### 証明を振り返る
像の元には必ず元の型に原像があります。その原像の類を取れば、商集合からも同じ値に届きます。
"
