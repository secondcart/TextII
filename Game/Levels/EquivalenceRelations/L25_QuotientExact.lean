import Game.Topics.EquivalenceRelations

World "EquivalenceRelations"
Level 25
Title "商型：同値でない代表元は異なる"

Introduction "
逆に `Quotient.exact` は商型の等号から代表元の関係を取り出します。1 と 2 が同じ類を表すと仮定して矛盾を探します。
"

/-- 商型：同値でない代表元は異なる。 -/
Statement : TextII.q3 1 ≠ TextII.q3 2 := by
  Hint (strict := true) "二つの商の元が等しいと仮定します。"
  Hint (hidden := true) (strict := true) "入力例　`intro h`"
  intro h
  Hint (strict := true) "q3 を展開します。"
  Hint (hidden := true) (strict := true) "入力例　`unfold TextII.q3 at {h}`"
  unfold TextII.q3 at h
  Hint (strict := true) "商の等号から合同関係を導きます。途中で使う `TextII.modRel 3 1 2` を先に示しましょう。"
  Hint (hidden := true) (strict := true) "入力例　`have hr : TextII.modRel 3 1 2 := Quotient.exact {h}`"
  have hr : TextII.modRel 3 1 2 := Quotient.exact h
  Hint (strict := true) "1-2=3*k を満たす整数を取り出します。"
  Hint (hidden := true) (strict := true) "入力例　`rcases {hr} with ⟨k, hk⟩`"
  rcases hr with ⟨k, hk⟩
  Hint (strict := true) "このような整数は存在しません。"
  Hint (hidden := true) (strict := true) "入力例　`omega`"
  omega

NewTheorem Quotient.exact

Conclusion "
### 紙の証明
もし二つの商型の元が等しければ 1 と 2 は法 3 で合同です。すなわち −1 が 3 の整数倍になり、矛盾します。したがって二つの商型の元は異なります。
"
