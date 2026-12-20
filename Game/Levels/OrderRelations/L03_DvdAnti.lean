import Game.Topics.OrderRelations

World "OrderRelations"
Level 3
Title "正の自然数の整除：反対称性"

Introduction "
第10回第21問では、符号が違う整数が互いに割り切れることがありました。正の自然数に限ると、割る数と割られる数の大小について何が言えますか。`b.property` は `0 < b.val` の証明です。
"

/-- 正の自然数の整除：反対称性。 -/
Statement : TextII.RelAntisymm TextII.dvdOrder := by
  Hint "互いに割り切れる正の自然数を取ります。"
  Hint (hidden := true) "入力例　`intro a b hab hba`"
  intro a b hab hba
  Hint (strict := true) "正の {b} を {a} が割るので {a} の値は {b} 以下です。"
  Hint (hidden := true) (strict := true) "入力例　`have h1 : {a}.val ≤ {b}.val := Nat.le_of_dvd {b}.property {hab}`"
  have h1 : a.val ≤ b.val := Nat.le_of_dvd b.property hab
  Hint (strict := true) "今度は {a} が正であることと、{b} が {a} を割り切ることを使います。反対称性に必要なもう一方の不等式は何ですか。"
  Hint (hidden := true) (strict := true) "入力例　`have h2 : {b}.val ≤ {a}.val := Nat.le_of_dvd {a}.property {hba}`"
  have h2 : b.val ≤ a.val := Nat.le_of_dvd a.property hba
  Hint "部分型の等号を値の等号に帰着させます。"
  Hint (hidden := true) "入力例　`apply Subtype.ext`"
  apply Subtype.ext
  Hint "自然数の大小関係の反対称性を使います。"
  Hint (hidden := true) "入力例　`exact le_antisymm {h1} {h2}`"
  exact le_antisymm h1 h2

NewTheorem Nat.le_of_dvd TextII.dvdOrderRefl

Conclusion "
### 証明を振り返る
正の自然数が互いに割り切れるなら、それぞれ相手以下です。両方向の不等式から値が等しくなり、正の自然数としても一致します。
"
