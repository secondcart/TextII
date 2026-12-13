import Game.Topics.OrderRelations

World "OrderRelations"
Level 3
Title "正の自然数の整除：反対称性"

Introduction "整数上の整除は反対称的ではありませんでしたが、正の自然数では反対称性が成立します。"

/-- 正の自然数の整除：反対称性。表示された命題を証明してください。 -/
Statement : TextII.RelAntisymm TextII.dvdOrder := by
  Hint "互いに割り切れる正の自然数を取ります。"
  intro a b hab hba
  Hint "第一の整除条件を自然数に移します。"
  change a.val ∣ b.val at hab
  Hint "逆向きの整除条件も自然数に移します。"
  change b.val ∣ a.val at hba
  Hint "正の b を a が割るので a の値は b 以下です。"
  have h1 : a.val ≤ b.val := Nat.le_of_dvd b.property hab
  Hint "逆方向にも同じ定理を適用します。"
  have h2 : b.val ≤ a.val := Nat.le_of_dvd a.property hba
  Hint "部分型の等号を値の等号に帰着させます。"
  apply Subtype.ext
  Hint "自然数の大小関係の反対称性を使います。"
  exact le_antisymm h1 h2

NewTheorem Nat.le_of_dvd Subtype.ext TextII.dvdOrderRefl

Conclusion "正である証明 a.property と b.property が必要です。"
