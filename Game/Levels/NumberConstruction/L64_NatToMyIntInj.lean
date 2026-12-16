import Game.Topics.NumberConstruction

open Set

World "NumberConstruction"
Level 64
Title "自然数から自作整数への単射"

Introduction "
数の範囲を広げるとき、元の二つの値が一つに潰れないことを調べます。商型の等号を代表元の同値性まで戻して比べます。

途中で `TextII.intRel (n, 0) (m, 0)` が分かると、どの条件に使えるでしょうか。
"

/-- 自然数から自作整数への単射。 -/
Statement : Function.Injective TextII.natToMyInt := by
  Hint (strict := true) "二つの像の等号を仮定します。"
  Hint (hidden := true) (strict := true) "入力例　`intro n m h`"
  intro n m h
  Hint (strict := true) "同値関係に戻します。途中で使う `TextII.intRel ({n}, 0) ({m}, 0)` を先に示しましょう。"
  Hint (hidden := true) (strict := true) "入力例　`have hr := TextII.intRelOfMkEq ({n}, 0) ({m}, 0) {h}`"
  have hr := TextII.intRelOfMkEq (n, 0) (m, 0) h
  Hint (strict := true) "自然数の等式を展開します。仮定の型を定義の中身で読み替えます。"
  Hint (hidden := true) (strict := true) "入力例　`change {n} + 0 = 0 + {m} at {hr}`"
  change n + 0 = 0 + m at hr
  Hint (strict := true) "結論を得ます。"
  Hint (hidden := true) (strict := true) "入力例　`omega`"
  omega

NewDefinition TextII.natToMyInt
NewTheorem TextII.sqrtCutNoSup

Conclusion "
### 証明を振り返る
n を (n, 0) の類に送ります。二つの類が等しいなら交差和は n + 0 = 0 + m となり、もとの自然数が一致します。
"
