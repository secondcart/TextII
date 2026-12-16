import Game.Topics.Relations

World "Relations"
Level 12
Title "自然数の順序：反射性"

Introduction "leRel a b は自然数 a ≤ b を表します。教科書の有限集合上の例を自然数全体に一般化します。"

/-- 自然数の順序：反射性。表示された命題を証明してください。 -/
Statement : TextII.RelRefl TextII.leRel := by
  Hint "反射性の定義を展開します。"
  Hint (hidden := true) "入力例：`unfold TextII.RelRefl`。変数名は画面に合わせてください。"
  unfold TextII.RelRefl
  Hint "任意の自然数 a を取ります。"
  Hint (hidden := true) "入力例：`intro a`。変数名は画面に合わせてください。"
  intro a
  Hint "leRel の定義に戻します。"
  Hint (hidden := true) "入力例：`change a ≤ a`。変数名は画面に合わせてください。"
  change a ≤ a
  Hint "不等号の反射律 le_refl a を使います。"
  Hint (hidden := true) "入力例：`exact le_refl a`。変数名は画面に合わせてください。"
  exact le_refl a

NewDefinition TextII.leRel
NewTheorem le_refl

Conclusion "任意の自然数 a は a ≤ a を満たします。\n\n### 証明の流れとLeanの対応\n1. 定義を展開する。 反射性の定義を展開します。 Lean：`unfold TextII.RelRefl`\n2. 仮定を置くか、任意の対象を固定する。 任意の自然数 a を取ります。 Lean：`intro a`\n3. 定義上等しい具体的な式に読み替える。 leRel の定義に戻します。 Lean：`change a ≤ a`\n4. 得られた証明を現在の結論に適用する。 不等号の反射律 le_refl a を使います。 Lean：`exact le_refl a`"
