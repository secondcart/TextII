import Game.Topics.FiniteInfinite

World "FiniteInfinite"
Level 28
Title "正の自然数を二倍する"

Introduction "TextII.PosNat は第4回で導入した正の自然数の型です。doublePos の正値性は n.property と omega で証明されています。"

/-- 正の自然数を二倍する。 -/
Statement (n : TextII.PosNat) : (TextII.doublePos n).val = 2 * n.val := by
  Hint "doublePos の値の定義を確認します。"
  rfl

NewDefinition TextII.doublePos
NewTheorem TextII.noEquivProper

Conclusion "教科書と同様、1から始まる自然数を扱います。"
