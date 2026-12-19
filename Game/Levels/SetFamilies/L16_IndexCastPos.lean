import Game.Topics.SetFamilies

World "SetFamilies"
Level 16
Title "正の添字を実数として扱う"

Introduction "
`n.property` は自然数としての `0 < n.val` の証明です。ゴールの `0 < ↑↑n` は `0 < (n.val : ℝ)` です。型変換後の正性を `Nat.cast_pos` で示しましょう。
"

/-- 正の添字を実数として扱う。 -/
Statement (n : TextII.PositiveIndex) : 0 < (n.val : ℝ) := by
  Hint "正の添字は自然数の値とその正値性を持ちます。この正値性を自然数から実数へ移します。"
  Hint (hidden := true) "入力例　`exact Nat.cast_pos.mpr {n}.property`"
  exact Nat.cast_pos.mpr n.property

NewTheorem Nat.cast_pos TextII.existsPositiveIndexGt

Conclusion "
### 証明を振り返る
正の自然数を実数として読んでも、0 より大きいという関係は保たれます。これで分母を払うときに不等号の向きが変わらないことが保証されます。
"
