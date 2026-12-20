import Game.Topics.Relations

World "Relations"
Level 3
Title "有限集合上の関係は直積の部分集合"

Introduction "
`TextII.smallSet` は自然数の集合 `{1, 2, 3}` です。`TextII.smallLess` は両成分がこの集合に属し、第一成分が第二成分より小さい順序対を集めます。直積への所属には、この三条件のうちどれが必要でしょうか。
"

/-- 有限集合上の関係は直積の部分集合。 -/
Statement : TextII.smallLess ⊆ Set.prod TextII.smallSet TextII.smallSet := by
  Hint "任意の順序対 p と `smallLess` への所属 hp を導入します。"
  Hint (hidden := true) "入力例　`intro p hp`"
  intro p hp
  Hint "{hp} の最初の条件と、残りの連言の最初の条件を組み合わせます。"
  Hint (hidden := true) "入力例　`exact ⟨{hp}.1, {hp}.2.1⟩`"
  exact ⟨hp.1, hp.2.1⟩

NewDefinition TextII.smallSet TextII.smallLess

Conclusion "
### 証明を振り返る
関係に含まれる各組の両成分はともに台集合に属します。大小の条件を忘れても直積に属するための二条件は残ります。
"
