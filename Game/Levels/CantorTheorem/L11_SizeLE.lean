import Game.Topics.CantorTheorem

open Set

universe cantorU

World "CantorTheorem"
Level 11
Title "冪集合の濃度は元の集合以上"

Introduction "冪集合の濃度は元の集合以上。定義と仮定の意味を確認しながら証明しましょう。"

/-- 冪集合の濃度は元の集合以上。 -/
Statement (α : Type*) : TextII.SizeLE α (Set α) := by
  Hint "一元集合への Embedding を証人に選びます。"
  Hint (hidden := true) "入力例：`exact ⟨TextII.cantorSingletonEmbedding α⟩`。変数名は画面に合わせてください。"
  exact ⟨TextII.cantorSingletonEmbedding α⟩

NewDefinition TextII.cantorSingletonEmbedding

Conclusion "冪集合の濃度は元の集合以上を確認しました。\n\n### 証明の流れとLeanの対応\n1. 得られた証明を現在の結論に適用する。 一元集合への Embedding を証人に選びます。 Lean：`exact ⟨TextII.cantorSingletonEmbedding α⟩`"
