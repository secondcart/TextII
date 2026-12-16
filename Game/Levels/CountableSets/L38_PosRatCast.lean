import Game.Topics.CountableSets

open Set

World "CountableSets"
Level 38
Title "正の自然数を正の有理数に変換する"

Introduction "正の自然数を正の有理数に変換する。各段階で仮定とゴールの対応を確認しましょう。"

/-- 正の自然数を正の有理数に変換する。 -/
Statement (n : TextII.PosNat) : (0 : ℚ) < (n.val : ℚ) := by
  Hint "自然数での正値性を有理数に移します。"
  Hint (hidden := true) "入力例：`exact_mod_cast n.property`。変数名は画面に合わせてください。"
  exact_mod_cast n.property

NewTactic «exact_mod_cast»

Conclusion "証明完了。ここで確認した内容を次の問題でも利用します。\n\n### 証明の流れとLeanの対応\n1. 現在のゴールに対応する証明操作を行う。 自然数での正値性を有理数に移します。 Lean：`exact_mod_cast n.property`"
