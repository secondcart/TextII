import Game.Topics.AdvancedExercises

open Set

World "AdvancedExercises"
Level 17
Title "商型と像の全単射は代表元の値を保つ"

Introduction "
第16問の全単射を逆写像付きの `Equiv` にまとめても、代表元 `a` の類の行き先は変わらないでしょうか。

`TextII.quotientRangeEquiv f` は `Equiv.ofBijective` で作った対応です。像の元から `.val` で値を取り出して比べます。
"

/-- 商型と像の全単射は代表元の値を保つ。 -/
Statement {α β : Type*} (f : α → β) (a : α) : (TextII.quotientRangeEquiv f (TextII.projection (TextII.fiberSetoid f) a)).val = f a := by
  Hint "順方向の写像をたどり、第6問の計算規則で両辺が一致するか確認しましょう。"
  Hint (hidden := true) "入力例　`rfl`"
  rfl

NewDefinition TextII.quotientRangeEquiv
NewTheorem TextII.reviewQuotientRangeBijective

Conclusion "
### 証明を振り返る
順方向は `TextII.quotientToRange f` のままなので、値は `f a` です。第16問での全単射性の証明に対し、逆写像を備えた `Equiv` にする段階で Lean の `Equiv.ofBijective` は古典的選択を使います。
"
