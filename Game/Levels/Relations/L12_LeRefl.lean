import Game.Topics.Relations

World "Relations"
Level 12
Title "自然数の順序：反射性"

Introduction "leRel a b は自然数 a ≤ b を表します。教科書の有限集合上の例を自然数全体に一般化します。"

/-- 自然数の順序：反射性。表示された命題を証明してください。 -/
Statement : TextII.RelRefl TextII.leRel := by
  Hint "反射性の定義を展開します。"
  unfold TextII.RelRefl
  Hint "任意の自然数 a を取ります。"
  intro a
  Hint "leRel の定義に戻します。"
  change a ≤ a
  Hint "不等号の反射律 le_refl a を使います。"
  exact le_refl a

NewDefinition TextII.leRel
NewTheorem le_refl

Conclusion "任意の自然数 a は a ≤ a を満たします。"
