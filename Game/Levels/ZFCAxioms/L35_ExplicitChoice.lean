import Game.Topics.ZFCAxioms

open Set

World "ZFCAxioms"
Level 35
Title "明示的な規則による選択"

Introduction "明示的な規則による選択。どの仮定が必要かを確認しながら証明しましょう。"

/-- 明示的な規則による選択。 -/
Statement : ∃ c : ℕ → ℕ, ∀ n, c n = n ∨ c n = n + 1 := by
  Hint "具体的に各 n を選ぶ関数を与えます。"
  Hint (hidden := true) "入力例：`refine ⟨fun n => n, ?_⟩`。変数名は画面に合わせてください。"
  refine ⟨fun n => n, ?_⟩
  Hint "任意の添字について確認します。"
  Hint (hidden := true) "入力例：`intro n`。変数名は画面に合わせてください。"
  intro n
  Hint "選んだ値は第一の候補 n に等しいです。"
  Hint (hidden := true) "入力例：`exact Or.inl rfl`。変数名は画面に合わせてください。"
  exact Or.inl rfl

NewTheorem TextII.chooseAll TextII.explicitChoice

Conclusion "明示的な規則がある場合、今回の証明に選択の原理は不要です。次章では選択公理の役割をさらに学びます。\n\n### 証明の流れとLeanの対応\n1. 現在のゴールに対応する証明操作を行う。 具体的に各 n を選ぶ関数を与えます。 Lean：`refine ⟨fun n => n, ?_⟩`\n2. 仮定を置くか、任意の対象を固定する。 任意の添字について確認します。 Lean：`intro n`\n3. 得られた証明を現在の結論に適用する。 選んだ値は第一の候補 n に等しいです。 Lean：`exact Or.inl rfl`"
