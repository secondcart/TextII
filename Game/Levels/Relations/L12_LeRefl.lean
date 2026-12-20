import Game.Topics.Relations

World "Relations"
Level 12
Title "自然数の順序：反射性"

Introduction "
第3問の `TextII.smallLess` では有限集合上の `<` を調べました。ここからは自然数全体で、等号も許す `≤` を調べます。`TextII.leRel a b` は `a ≤ b` を表します。
"

/-- 自然数の順序：反射性。 -/
Statement : TextII.RelRefl TextII.leRel := by
  Hint "反射性の定義を展開します。"
  Hint (hidden := true) "入力例　`unfold TextII.RelRefl`"
  unfold TextII.RelRefl
  Hint "任意の自然数 a を取ります。"
  Hint (hidden := true) "入力例　`intro a`"
  intro a
  Hint "任意の元を自分自身と比較する順序の定理を探しましょう。"
  Hint (hidden := true) "入力例　`exact le_refl {a}`"
  exact le_refl a

NewDefinition TextII.leRel
NewTheorem le_refl

Conclusion "
### 証明を振り返る
どの自然数 a についても `a ≤ a` が成り立ちます。同じ数を両辺に置いてもよい点が `<` との違いです。
"
