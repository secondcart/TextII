import Game.Topics.StructureIsomorphisms

open Set

World "StructureIsomorphisms"
Level 19
Title "整数から偶数全体への単射性"

Introduction "
整数 n を偶数 2n に送ります。値を偶数の部分型に入れるには偶数である証明が必要です。二つの値を比べるときには整数の等式に戻せます。

途中で `↑(TextII.evenDouble m) = ↑(TextII.evenDouble n)` が分かると、どの条件に使えるでしょうか。
"

/-- 整数から偶数全体への単射性。 -/
Statement : Function.Injective TextII.evenDouble := by
  Hint (strict := true) "二つの出力が等しいと仮定します。"
  Hint (hidden := true) (strict := true) "入力例　`intro m n h`"
  intro m n h
  Hint (strict := true) "部分型の値を取る関数の定義域を明示して等号を得ます。"
  Hint (hidden := true) (strict := true) "入力例　`have hv := congrArg (fun z : TextII.EvenInt => z.val) {h}`"
  have hv := congrArg (fun z : TextII.EvenInt => z.val) h
  Hint (strict := true) "2倍する写像の定義を展開します。仮定の型を定義の中身で読み替えます。"
  Hint (hidden := true) (strict := true) "入力例　`change 2 * {m} = 2 * {n} at {hv}`"
  change 2 * m = 2 * n at hv
  Hint (strict := true) "2倍が等しければ元も等しいです。"
  Hint (hidden := true) (strict := true) "入力例　`omega`"
  omega

NewDefinition TextII.evenDouble
NewTheorem TextII.evenAddClosed

Conclusion "
### 証明を振り返る
整数を 2 倍した結果が等しければ、共通の因子 2 を消して元の整数の等号を得られます。この対応は単射です。
"
