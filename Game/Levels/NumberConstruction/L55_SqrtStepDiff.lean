import Game.Topics.NumberConstruction

open Set

World "NumberConstruction"
Level 55
Title "発展：更新式と元の差"

Introduction "field_simp は分母を払うタクティクです。非零分母を確認してから ring で整理します。"

/-- 発展：更新式と元の差。 -/
Statement (q : ℚ) (h : 0 < q) : TextII.sqrtStep q - q = (2 - q ^ 2) / (q + 2) := by
  Hint "分母が非零です。"
  have hd : q + 2 ≠ 0 := by linarith
  Hint "更新式を展開します。"
  unfold TextII.sqrtStep
  Hint "分母を払って多項式の等式にします。"
  field_simp [hd] <;> ring

NewTactic «field_simp»
NewDefinition TextII.sqrtStep
NewTheorem TextII.sqrtCutDownward

Conclusion "この問題をクリアしました。次の問題へ進みましょう。"
