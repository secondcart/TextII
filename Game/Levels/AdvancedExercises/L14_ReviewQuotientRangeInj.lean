import Game.Topics.AdvancedExercises

open Set

World "AdvancedExercises"
Level 14
Title "単射の条件を商集合から像への写像に使う"

Introduction "
第13問で得た条件を第9問に当てはめると、商集合から像への写像の何が分かるでしょうか。

第16回の単射性の結論を直接使わず、関係に `TextII.fiberSetoid f`、写像に `TextII.toRange f` を指定して証明します。
"

/-- 単射の条件を商集合から像への写像に使う。 -/
Statement {α β : Type*} (f : α → β) : Function.Injective (TextII.quotientToRange f) := by
  Hint "`TextII.descendInjIff` のどちらの向きで単射性を結論にできますか。代表元によらないことは `TextII.toRangeRespect` が保証します。"
  Hint (hidden := true) "入力例　`apply (TextII.descendInjIff (TextII.fiberSetoid {f}) (TextII.toRange {f}) (TextII.toRangeRespect {f})).mpr`"
  apply (TextII.descendInjIff (TextII.fiberSetoid f) (TextII.toRange f) (TextII.toRangeRespect f)).mpr
  Hint "二つの代表元と、像の中での値の等号を受け取ります。"
  Hint (hidden := true) "入力例　`intro a b h`"
  intro a b h
  Hint "等号 `{h}` から `{a}` と `{b}` の同値性を示すのは第13問です。"
  Hint (hidden := true) "入力例　`exact TextII.reviewRangeFiber {f} {a} {b} {h}`"
  exact TextII.reviewRangeFiber f a b h

NewTheorem TextII.reviewRangeFiber
DisabledTheorem TextII.quotientToRangeInjective TextII.quotientToRangeBijective

Conclusion "
### 証明を振り返る
像で値が一致する二元は同じ類に入ります。第9問の条件を満たすので、異なる類が同じ値に移ることはありません。
"
