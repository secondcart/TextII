import Game.Topics.ZFCAxioms

open Set

World "ZFCAxioms"
Level 35
Title "明示的な規則による選択"

Introduction "明示的な規則による選択。どの仮定が必要かを確認しながら証明しましょう。"

/-- 明示的な規則による選択。 -/
Statement : ∃ c : ℕ → ℕ, ∀ n, c n = n ∨ c n = n + 1 := by
  Hint "具体的に各 n を選ぶ関数を与えます。"
  refine ⟨fun n => n, ?_⟩
  Hint "任意の添字について確認します。"
  intro n
  Hint "選んだ値は第一の候補 n に等しいです。"
  exact Or.inl rfl

NewTheorem TextII.chooseAll TextII.explicitChoice

Conclusion "明示的な規則がある場合、今回の証明に選択の原理は不要です。次章では選択公理の役割をさらに学びます。"
