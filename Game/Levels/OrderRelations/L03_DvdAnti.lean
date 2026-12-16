import Game.Topics.OrderRelations

World "OrderRelations"
Level 3
Title "正の自然数の整除：反対称性"

Introduction "
半順序の三条件は反射性、反対称性、推移性です。整除では符号が違う反例を避けるために正の自然数を使います。

整数上の整除は反対称的ではありませんでしたが、正の自然数では反対称性が成立します。
"

/-- 正の自然数の整除：反対称性。 -/
Statement : TextII.RelAntisymm TextII.dvdOrder := by
  Hint (strict := true) "互いに割り切れる正の自然数を取ります。"
  Hint (hidden := true) (strict := true) "入力例　`intro a b hab hba`"
  intro a b hab hba
  Hint (strict := true) "正の {b} を {a} が割るので {a} の値は {b} 以下です。"
  Hint (hidden := true) (strict := true) "入力例　`have h1 : {a}.val ≤ {b}.val := Nat.le_of_dvd {b}.property {hab}`"
  have h1 : a.val ≤ b.val := Nat.le_of_dvd b.property hab
  Hint (strict := true) "逆方向にも同じ定理を適用します。途中で使う `↑{b} ≤ ↑{a}` を先に示しましょう。"
  Hint (hidden := true) (strict := true) "入力例　`have h2 : {b}.val ≤ {a}.val := Nat.le_of_dvd {a}.property {hba}`"
  have h2 : b.val ≤ a.val := Nat.le_of_dvd a.property hba
  Hint (strict := true) "部分型の等号を値の等号に帰着させます。"
  Hint (hidden := true) (strict := true) "入力例　`apply Subtype.ext`"
  apply Subtype.ext
  Hint (strict := true) "自然数の大小関係の反対称性を使います。"
  Hint (hidden := true) (strict := true) "入力例　`exact le_antisymm {h1} {h2}`"
  exact le_antisymm h1 h2

NewTheorem Nat.le_of_dvd TextII.dvdOrderRefl

Conclusion "
### 証明を振り返る
正の自然数が互いに割り切れるなら、それぞれ相手以下です。両方向の不等式から値が等しくなり、正の自然数としても一致します。
"
