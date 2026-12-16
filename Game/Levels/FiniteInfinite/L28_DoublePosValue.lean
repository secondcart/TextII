import Game.Topics.FiniteInfinite

World "FiniteInfinite"
Level 28
Title "正の自然数を二倍する"

Introduction "TextII.PosNat は第4回で導入した正の自然数の型です。doublePos の正値性は n.property と omega で証明されています。"

/-- 正の自然数を二倍する。 -/
Statement (n : TextII.PosNat) : (TextII.doublePos n).val = 2 * n.val := by
  Hint "doublePos の値の定義を確認します。"
  Hint (hidden := true) "入力例：`rfl`。変数名は画面に合わせてください。"
  rfl

NewDefinition TextII.doublePos
NewTheorem TextII.noEquivProper

Conclusion "教科書と同様、1から始まる自然数を扱います。\n\n### 証明の流れとLeanの対応\n1. 両辺が定義上等しいことを確認する。 doublePos の値の定義を確認します。 Lean：`rfl`"
