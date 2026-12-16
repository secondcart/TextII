import Game.Topics.CountableSets

open Set

World "CountableSets"
Level 45
Title "定理19.6：有理数は可算無限"

Introduction "定理19.6：有理数は可算無限。各段階で仮定とゴールの対応を確認しましょう。"

/-- 定理19.6：有理数は可算無限。 -/
Statement : TextII.CountablyInfinite ℚ := by
  Hint "証明済みの可算性を局所型クラスとして利用します。"
  Hint (hidden := true) "入力例：`letI : Countable ℚ := TextII.rationalsCountable`。変数名は画面に合わせてください。"
  letI : Countable ℚ := TextII.rationalsCountable
  Hint "有理数から自然数への単射を得ます。"
  Hint (hidden := true) "入力例：`rcases Countable.exists_injective_nat ℚ with ⟨f, hf⟩`。変数名は画面に合わせてください。"
  rcases Countable.exists_injective_nat ℚ with ⟨f, hf⟩
  Hint "二方向の単射から全単射を得ます。"
  Hint (hidden := true) "入力例：`rcases TextII.schroederBernstein (fun n : ℕ => (n : ℚ)) f TextII.natRatInj hf with ⟨g, hg⟩`。変数名は画面に合わせてください。"
  rcases TextII.schroederBernstein (fun n : ℕ => (n : ℚ)) f TextII.natRatInj hf with ⟨g, hg⟩
  Hint "可算無限性を結論づけます。"
  Hint (hidden := true) "入力例：`exact ⟨Equiv.ofBijective g hg⟩`。変数名は画面に合わせてください。"
  exact ⟨Equiv.ofBijective g hg⟩

NewTheorem TextII.natRatInj

Conclusion "証明完了。ここで確認した内容を次の問題でも利用します。\n\n### 証明の流れとLeanの対応\n1. 現在のゴールに対応する証明操作を行う。 証明済みの可算性を局所型クラスとして利用します。 Lean：`letI : Countable ℚ := TextII.rationalsCountable`\n2. 仮定を分解し、必要な証人や条件を取り出す。 有理数から自然数への単射を得ます。 Lean：`rcases Countable.exists_injective_nat ℚ with ⟨f, hf⟩`\n3. 仮定を分解し、必要な証人や条件を取り出す。 二方向の単射から全単射を得ます。 Lean：`rcases TextII.schroederBernstein (fun n : ℕ => (n : ℚ)) f TextII.natRatInj hf with ⟨g, hg⟩`\n4. 得られた証明を現在の結論に適用する。 可算無限性を結論づけます。 Lean：`exact ⟨Equiv.ofBijective g hg⟩`"
