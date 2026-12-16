import Game.Topics.AdvancedExercises

open Set

World "AdvancedExercises"
Level 34
Title "無限列の交互配置は単射"

Introduction "
二本の二値列を偶数番目と奇数番目に交互に置きます。どちらも取り出せることを確認してから、三進符号で一本の実数に移します。

順序対の外延性と関数の外延性を組み合わせます。
"

/-- 無限列の交互配置は単射。 -/
Statement : Function.Injective TextII.interleave := by
  Hint (strict := true) "配置結果が等しいと仮定します。"
  Hint (hidden := true) (strict := true) "入力例　`intro p q h`"
  intro p q h
  Hint (strict := true) "順序対の等号を二つの成分の等号に帰着します。"
  Hint (hidden := true) (strict := true) "入力例　`apply Prod.ext`"
  apply Prod.ext
  Hint (strict := true) "第一の列を関数の外延性で比較します。"
  Hint (hidden := true) (strict := true) "入力例　`funext n`"
  funext n
  Hint (strict := true) "偶数添字での等号を得ます。途中で使う `TextII.interleave {p} (2 * {n}) = TextII.interleave {q} (2 * {n})` を先に示しましょう。"
  Hint (hidden := true) (strict := true) "入力例　`have he := congrFun {h} (2 * {n})`"
  have he := congrFun h (2 * n)
  Hint (strict := true) "第一の列に戻します。"
  Hint (hidden := true) (strict := true) "入力例　`rw [TextII.interleaveEven {p} {n}, TextII.interleaveEven {q} {n}] at {he}`"
  rw [TextII.interleaveEven p n, TextII.interleaveEven q n] at he
  Hint (strict := true) "得られた成分の等号を使います。"
  Hint (hidden := true) (strict := true) "入力例　`exact {he}`"
  exact he
  Hint (strict := true) "第二の列も関数の外延性で比較します。"
  Hint (hidden := true) (strict := true) "入力例　`funext n`"
  funext n
  Hint (strict := true) "奇数添字での等号を得ます。途中で使う `TextII.interleave {p} (2 * {n} + 1) = TextII.interleave {q} (2 * {n} + 1)` を先に示しましょう。"
  Hint (hidden := true) (strict := true) "入力例　`have he := congrFun {h} (2 * {n} + 1)`"
  have he := congrFun h (2 * n + 1)
  Hint (strict := true) "第二の列に戻します。"
  Hint (hidden := true) (strict := true) "入力例　`rw [TextII.interleaveOdd {p} {n}, TextII.interleaveOdd {q} {n}] at {he}`"
  rw [TextII.interleaveOdd p n, TextII.interleaveOdd q n] at he
  Hint (strict := true) "目標は `{p}.2 {n} = {q}.2 {n}` です。成分の等号が目標です。"
  Hint (hidden := true) (strict := true) "入力例　`exact {he}`"
  exact he

NewTheorem TextII.interleaveOdd

Conclusion "
### 証明を振り返る
交互配置した二列が一致すれば、偶数位置同士も奇数位置同士も一致します。それぞれから元の列が復元できるので、入力の組も同じです。
"
