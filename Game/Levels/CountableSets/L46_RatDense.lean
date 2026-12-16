import Game.Topics.CountableSets

open Set

World "CountableSets"
Level 46
Title "有理数の稠密性"

Introduction "
有理数は整数の分子と正の分母の組で表せます。重複を許して並べるために必要なのは全射です。逆向きの単射には自然数をそのまま使えます。

最初に選ぶ対象と、その選び方が条件を満たすことの証明を分けて考えます。
"

/-- 有理数の稠密性。 -/
Statement (a b : ℚ) (h : a < b) : ∃ c : ℚ, a < c ∧ c < b := by
  Hint (strict := true) "二つの有理数の中点を選びます。"
  Hint (hidden := true) (strict := true) "入力例　`refine ⟨({a} + {b}) / 2, ?_, ?_⟩`"
  refine ⟨(a + b) / 2, ?_, ?_⟩
  Hint (strict := true) "中点がaより大きいことを示します。"
  Hint (hidden := true) (strict := true) "入力例　`linarith`"
  linarith
  Hint (strict := true) "中点がbより小さいことを示します。"
  Hint (hidden := true) (strict := true) "入力例　`linarith`"
  linarith

NewTheorem TextII.rationalsCountablyInfinite

Conclusion "
### 証明を振り返る
異なる二つの有理数の間には、その平均という別の有理数があります。稠密であることと自然数で番号を付けられることは両立します。
"
