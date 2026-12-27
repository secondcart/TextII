import Game.Topics.NumberConstruction

open Set

World "NumberConstruction"
Level 6
Title "商型の等号から同値関係"

Introduction "
第5問とは逆に、同じ整数を表すという情報から、もとの組の間にどんな関係を取り戻せますか。
"

/-- 商型の等号から同値関係。 -/
Statement (p q : TextII.IntPair) (h : TextII.mkInt p = TextII.mkInt q) : TextII.intRel p q := by
  Hint "`Quotient.sound` と逆向きの `Quotient.exact` に、類の等式を渡します。"
  Hint (hidden := true) "入力例　`exact Quotient.exact {h}`"
  exact Quotient.exact h

NewTheorem TextII.intMkEqOfRel

Conclusion "
### 証明を振り返る
同値類が等しいなら、その代表元は同値です。第5問と合わせると、整数の等号と交差和の等式を両方向に読み替えられます。
"
