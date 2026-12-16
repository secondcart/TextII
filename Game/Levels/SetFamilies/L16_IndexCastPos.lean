import Game.Topics.SetFamilies

World "SetFamilies"
Level 16
Title "正の添字を実数として扱う"

Introduction "n.property は自然数としての 0 < n.val の証明です。型変換後の正性は Nat.cast_pos から得られます。"

/-- 正の添字を実数として扱う。表示された命題を証明してください。 -/
Statement (n : TextII.PositiveIndex) : 0 < (n.val : ℝ) := by
  Hint "得られた証明を現在の結論に適用する。"
  Hint (hidden := true) "`exact Nat.cast_pos.mpr n.property` で自然数の正性を実数へ移します。"
  exact Nat.cast_pos.mpr n.property

NewTheorem Nat.cast_pos TextII.existsPositiveIndexGt

Conclusion "講座の exact_mod_cast に対応する証明です。分母が正であることを明示する準備になります。\n\n### 証明の流れとLeanの対応\n1. 得られた証明を現在の結論に適用する。 Lean：`exact Nat.cast_pos.mpr n.property`"
