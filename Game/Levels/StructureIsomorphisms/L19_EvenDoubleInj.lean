import Game.Topics.StructureIsomorphisms

open Set

World "StructureIsomorphisms"
Level 19
Title "整数から偶数全体への単射性"

Introduction "整数から偶数全体への単射性。定義と既習の定理を一つずつ使いましょう。"

/-- 整数から偶数全体への単射性。 -/
Statement : Function.Injective TextII.evenDouble := by
  Hint "二つの出力が等しいと仮定します。"
  intro m n h
  Hint "部分型の値を取る関数の定義域を明示して等号を得ます。"
  have hv := congrArg (fun z : TextII.EvenInt => z.val) h
  Hint "2倍する写像の定義を展開します。"
  change 2 * m = 2 * n at hv
  Hint "2倍が等しければ元も等しいです。"
  omega

NewDefinition TextII.evenDouble
NewTheorem TextII.evenAddClosed

Conclusion "この問題をクリアしました。次の問題へ進みましょう。"
