import Game.Topics.CountableSets

open Set

World "CountableSets"
Level 38
Title "正の自然数を正の有理数に変換する"

Introduction "
正の分数を作る前に、自然数としての正性を有理数の不等式に移します。`exact_mod_cast h` は型変換を整理してから証明 h を使います。`n.property` はどの型での正性でしょうか。
"

/-- 正の自然数を正の有理数に変換する。 -/
Statement (n : TextII.PosNat) : (0 : ℚ) < (n.val : ℚ) := by
  Hint "自然数での正値性を有理数に移します。"
  Hint (hidden := true) "入力例　`exact_mod_cast {n}.property`"
  exact_mod_cast n.property

NewTactic «exact_mod_cast»

Conclusion "
### 証明を振り返る
`n.property` は自然数での `0 < n.val` です。有理数に移しても正性は保たれます。画面の `↑↑n` は、正の自然数から自然数の値を取り出し、さらに有理数に移したものです。
"
