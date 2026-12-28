import Game.Topics.AdvancedExercises

open Set

World "AdvancedExercises"
Level 34
Title "無限列の交互配置は単射"

Introduction "
交互に並べた結果が等しければ、もとの二本もそれぞれ等しいでしょうか。

組の等号を成分に分けたあと、各列を任意の位置で比べます。
"

/-- 無限列の交互配置は単射。 -/
Statement : Function.Injective TextII.interleave := by
  Hint "二組の列と、交互に並べた結果の等号を受け取ります。"
  Hint (hidden := true) "入力例　`intro p q h`"
  intro p q h
  Hint "`Prod.ext` で第一の列と第二の列の等号に分けます。"
  Hint (hidden := true) "入力例　`apply Prod.ext`"
  apply Prod.ext
  Hint "第一の列を関数と見て、任意の位置での等号に移ります。"
  Hint (hidden := true) "入力例　`funext n`"
  funext n
  Hint (strict := true) "`{h}` をどの偶数位置で読めば、第一の列の位置 `{n}` を比べられますか。"
  Hint (hidden := true) (strict := true) "入力例　`have he := congrFun {h} (2 * {n})`"
  have he := congrFun h (2 * n)
  Hint "`{he}` の両辺を第32問の等式で書き換えます。"
  Hint (hidden := true) "入力例　`rw [TextII.interleaveEven {p} {n}, TextII.interleaveEven {q} {n}] at {he}`"
  rw [TextII.interleaveEven p n, TextII.interleaveEven q n] at he
  Hint "第一の列の成分の等号 `{he}` を使います。"
  Hint (hidden := true) "入力例　`exact {he}`"
  exact he
  Hint "第二の列でも、関数の外延性で位置を一つ固定します。"
  Hint (hidden := true) "入力例　`funext n`"
  funext n
  Hint (strict := true) "`{h}` を第二の列の位置 `{n}` に対応する奇数位置で読みます。"
  Hint (hidden := true) (strict := true) "入力例　`have he := congrFun {h} (2 * {n} + 1)`"
  have he := congrFun h (2 * n + 1)
  Hint "今度は第33問で `{he}` の両辺を書き換えます。"
  Hint (hidden := true) "入力例　`rw [TextII.interleaveOdd {p} {n}, TextII.interleaveOdd {q} {n}] at {he}`"
  rw [TextII.interleaveOdd p n, TextII.interleaveOdd q n] at he
  Hint "第二の列の成分の等号 `{he}` で結びましょう。"
  Hint (hidden := true) "入力例　`exact {he}`"
  exact he

NewTheorem TextII.interleaveOdd

Conclusion "
### 証明を振り返る
偶数位置で第一の列を、奇数位置で第二の列を復元できます。交互に並べた結果から元の組が決まるので、この操作は単射です。
"
