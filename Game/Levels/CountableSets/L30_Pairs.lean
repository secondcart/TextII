import Game.Topics.CountableSets

open Set

World "CountableSets"
Level 30
Title "定理19.4：自然数の組は可算無限"

Introduction "定理19.4：自然数の組は可算無限。各段階で仮定とゴールの対応を確認しましょう。"

/-- 定理19.4：自然数の組は可算無限。 -/
Statement : TextII.CountablyInfinite (ℕ × ℕ) := by
  Hint "対角線の全単射を逆向きに利用します。"
  exact ⟨TextII.diagEquiv.symm⟩

NewDefinition TextII.diagEquiv
NewTheorem TextII.diagSurj

Conclusion "証明完了。ここで確認した内容を次の問題でも利用します。"
