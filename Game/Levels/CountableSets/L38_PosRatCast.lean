import Game.Topics.CountableSets

open Set

World "CountableSets"
Level 38
Title "正の自然数を正の有理数に変換する"

Introduction "
有理数は整数の分子と正の分母の組で表せます。重複を許して並べるために必要なのは全射です。逆向きの単射には自然数をそのまま使えます。

ここで示すのは `0 < ↑↑n` です。
"

/-- 正の自然数を正の有理数に変換する。 -/
Statement (n : TextII.PosNat) : (0 : ℚ) < (n.val : ℚ) := by
  Hint (strict := true) "自然数での正値性を有理数に移します。"
  Hint (hidden := true) (strict := true) "入力例　`exact_mod_cast {n}.property`"
  exact_mod_cast n.property

NewTactic «exact_mod_cast»

Conclusion "
### 証明を振り返る
正の自然数を有理数として読んでも 0 との大小関係は保たれます。特に分母として使うとき、0 で割る心配はありません。
"
