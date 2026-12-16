import Game.Topics.CountableSets

open Set

World "CountableSets"
Level 3
Title "命題19.2：単射による可算性"

Introduction "命題19.2：単射による可算性。各段階で仮定とゴールの対応を確認しましょう。"

/-- 命題19.2：単射による可算性。 -/
Statement {α β : Type*} [Countable β] (f : α → β) (hf : Function.Injective f) : Countable α := by
  Hint "βから自然数への単射を取り出します。"
  Hint (hidden := true) "入力例：`rcases Countable.exists_injective_nat β with ⟨g, hg⟩`。変数名は画面に合わせてください。"
  rcases Countable.exists_injective_nat β with ⟨g, hg⟩
  Hint "自然数への単射の存在を示します。"
  Hint (hidden := true) "入力例：`apply (countable_iff_exists_injective α).mpr`。変数名は画面に合わせてください。"
  apply (countable_iff_exists_injective α).mpr
  Hint "二つの単射を合成します。"
  Hint (hidden := true) "入力例：`refine ⟨g ∘ f, ?_⟩`。変数名は画面に合わせてください。"
  refine ⟨g ∘ f, ?_⟩
  Hint "第16回の合成の単射性を利用します。"
  Hint (hidden := true) "入力例：`exact TextII.compInjective f g hf hg`。変数名は画面に合わせてください。"
  exact TextII.compInjective f g hf hg

NewTheorem Countable.exists_injective_nat

Conclusion "証明完了。ここで確認した内容を次の問題でも利用します。\n\n### 証明の流れとLeanの対応\n1. 仮定を分解し、必要な証人や条件を取り出す。 βから自然数への単射を取り出します。 Lean：`rcases Countable.exists_injective_nat β with ⟨g, hg⟩`\n2. 結論を導く定理の前提を新たな目標とする。 自然数への単射の存在を示します。 Lean：`apply (countable_iff_exists_injective α).mpr`\n3. 現在のゴールに対応する証明操作を行う。 二つの単射を合成します。 Lean：`refine ⟨g ∘ f, ?_⟩`\n4. 得られた証明を現在の結論に適用する。 第16回の合成の単射性を利用します。 Lean：`exact TextII.compInjective f g hf hg`"
