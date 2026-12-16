import Game.Topics.Relations

World "Relations"
Level 12
Title "自然数の順序：反射性"

Introduction "
leRel a b は自然数 a ≤ b を表します。有限集合上の例を自然数全体に一般化します。
"

/-- 自然数の順序：反射性。 -/
Statement : TextII.RelRefl TextII.leRel := by
  Hint (strict := true) "反射性の定義を展開します。"
  Hint (hidden := true) (strict := true) "入力例　`unfold TextII.RelRefl`"
  unfold TextII.RelRefl
  Hint (strict := true) "任意の自然数 a を取ります。"
  Hint (hidden := true) (strict := true) "入力例　`intro a`"
  intro a
  Hint (strict := true) "不等号の反射律 le_refl {a} を使います。"
  Hint (hidden := true) (strict := true) "入力例　`exact le_refl {a}`"
  exact le_refl a

NewDefinition TextII.leRel
NewTheorem le_refl

Conclusion "
### 証明を振り返る
任意の自然数 a に対して a ≤ a が成り立ちます。等しい場合も許すことが、狭い不等号との違いです。
"
