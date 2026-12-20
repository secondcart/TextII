import Game.Topics.EquivalenceRelations

World "EquivalenceRelations"
Level 25
Title "商型：同値でない代表元から作った商の元は異なる"

Introduction "
第24問とは逆向きに、`Quotient.exact` で商の元の等号から代表元の関係を取り出します。仮定に現れる `⟦1⟧ = ⟦2⟧` が真なら、`1 ≈ 2`、つまり `TextII.modRel 3 1 2` が成り立つはずです。第3問と比べてください。
"

/-- 商型：同値でない代表元から作った商の元は異なる。 -/
Statement : TextII.q3 1 ≠ TextII.q3 2 := by
  Hint "二つの商の元が等しいと仮定します。"
  Hint (hidden := true) "入力例　`intro h`"
  intro h
  Hint "仮定 {h} の写像の定義を開き、`⟦1⟧ = ⟦2⟧` の形にします。"
  Hint (hidden := true) "入力例　`unfold TextII.q3 at {h}`"
  unfold TextII.q3 at h
  Hint (strict := true) "商の元の等号 {h} から `1 ≈ 2` を取り出し、法 3 の合同として名前を付けましょう。"
  Hint (hidden := true) (strict := true) "入力例　`have hr : TextII.modRel 3 1 2 := Quotient.exact {h}`"
  have hr : TextII.modRel 3 1 2 := Quotient.exact h
  Hint "1-2=3*k を満たす整数を取り出します。"
  Hint (hidden := true) "入力例　`rcases {hr} with ⟨k, hk⟩`"
  rcases hr with ⟨k, hk⟩
  Hint "このような整数は存在しません。"
  Hint (hidden := true) "入力例　`omega`"
  omega

NewTheorem Quotient.exact

Conclusion "
### 紙の証明
もし `⟦1⟧ = ⟦2⟧` なら、`Quotient.exact` によって `1 ≈ 2` が従います。ところが 1 − 2 = −1 は 3 の整数倍ではありません。したがって二つの商の元は異なります。

### 紙で考える課題
法 3 の商型 `TextII.ModThree` の元はいくつありますか。すべての整数を代表できる候補を挙げ、その候補で十分な理由と、異なる候補が同じ商の元を表さない理由を分けて説明しましょう。
"
