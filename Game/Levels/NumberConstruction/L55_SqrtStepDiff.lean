import Game.Topics.NumberConstruction

open Set

World "NumberConstruction"
Level 55
Title "発展：更新式と元の差"

Introduction "
field_simp は分母を払うタクティクです。非零分母を確認してから ring で整理します。
"

/-- 発展：更新式と元の差。 -/
Statement (q : ℚ) (h : 0 < q) : TextII.sqrtStep q - q = (2 - q ^ 2) / (q + 2) := by
  Hint (strict := true) "分母が非零です。途中で使う `{q} + 2 ≠ 0` を先に示しましょう。"
  Hint (hidden := true) (strict := true) "入力例　`have hd : {q} + 2 ≠ 0 := by linarith`"
  have hd : q + 2 ≠ 0 := by linarith
  Hint (strict := true) "更新式を展開します。"
  Hint (hidden := true) (strict := true) "入力例　`unfold TextII.sqrtStep`"
  unfold TextII.sqrtStep
  Hint (strict := true) "分母を払って多項式の等式にします。"
  Hint (hidden := true) (strict := true) "入力例　`field_simp [{hd}] <;> ring`"
  field_simp [hd] <;> ring

NewTactic «field_simp»
NewDefinition TextII.sqrtStep
NewTheorem TextII.sqrtCutDownward

Conclusion "
### 証明を振り返る
更新後の値と q の差は (2 − q²)/(q + 2) です。q が正なら分母は正なので、更新する方向は q² と 2 の比較で決まります。
"
