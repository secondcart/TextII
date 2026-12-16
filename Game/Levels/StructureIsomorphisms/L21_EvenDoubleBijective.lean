import Game.Topics.StructureIsomorphisms

open Set

World "StructureIsomorphisms"
Level 21
Title "整数と偶数全体は同じ濃度"

Introduction "
整数 n を偶数 2n に送ります。値を偶数の部分型に入れるには偶数である証明が必要です。二つの値を比べるときには整数の等式に戻せます。

入力が重ならないことと、出力に漏れがないことを分けて考えます。それぞれにどの補題を使えるでしょうか。
"

/-- 整数と偶数全体は同じ濃度。 -/
Statement : Function.Bijective TextII.evenDouble := by
  Hint (strict := true) "単射性と全射性を組み合わせます。"
  Hint (hidden := true) (strict := true) "入力例　`constructor`"
  constructor
  Hint (strict := true) "目標は `Function.Injective TextII.evenDouble` です。既に証明した単射性です。"
  Hint (hidden := true) (strict := true) "入力例　`exact TextII.evenDoubleInj`"
  exact TextII.evenDoubleInj
  Hint (strict := true) "目標は `Function.Surjective TextII.evenDouble` です。既に証明した全射性です。"
  Hint (hidden := true) (strict := true) "入力例　`exact TextII.evenDoubleSurj`"
  exact TextII.evenDoubleSurj

NewTheorem TextII.evenDoubleSurj

Conclusion "
### 証明を振り返る
2 倍写像は整数ごとに異なる偶数を割り当て、すべての偶数を尽くします。したがって整数全体と偶数全体は等濃です。
"
