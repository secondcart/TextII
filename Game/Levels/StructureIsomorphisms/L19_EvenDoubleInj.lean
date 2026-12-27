import Game.Topics.StructureIsomorphisms

open Set

World "StructureIsomorphisms"
Level 19
Title "整数から偶数全体への単射性"

Introduction "
整数 `n` を偶数 `2n` に送る `TextII.evenDouble` で、異なる入力の像が重なることはあるでしょうか。

出力の型は `TextII.EvenInt` です。整数としての値に注目しましょう。
"

/-- 整数から偶数全体への単射性。 -/
Statement : Function.Injective TextII.evenDouble := by
  Hint "二つの入力と、その像が等しいという仮定を受け取ります。"
  Hint (hidden := true) "入力例　`intro m n h`"
  intro m n h
  Hint (strict := true) "`congrArg` で両辺に `Subtype.val` を適用し、整数の等号に戻しましょう。"
  Hint (hidden := true) (strict := true) "入力例　`have hv := congrArg Subtype.val {h}`"
  have hv := congrArg Subtype.val h
  Hint "二つの出力の値を、入力を使った式に読み替えましょう。"
  Hint (hidden := true) "入力例　`change 2 * {m} = 2 * {n} at {hv}`"
  change 2 * m = 2 * n at hv
  Hint "両辺に共通の係数を消して、入力の等号を導きます。"
  Hint (hidden := true) "入力例　`omega`"
  omega

NewDefinition TextII.evenDouble
NewTheorem TextII.evenAddClosed

Conclusion "
### 証明を振り返る
部分型の元の等号から、その値の等号 `2 * m = 2 * n` が得られます。したがって `m = n` となり、この写像は単射です。
"
