import Game.Topics.CountableSets

open Set

World "CountableSets"
Level 7
Title "可算無限なら可算"

Introduction "可算無限なら可算。各段階で仮定とゴールの対応を確認しましょう。"

/-- 可算無限なら可算。 -/
Statement (α : Type*) (h : TextII.CountablyInfinite α) : Countable α := by
  Hint "自然数からαへの全単射を取り出します。"
  Hint (hidden := true) "入力例：`rcases h with ⟨e⟩`。変数名は画面に合わせてください。"
  rcases h with ⟨e⟩
  Hint "逆向きの単射によって可算性を得ます。"
  Hint (hidden := true) "入力例：`exact Function.Injective.countable e.symm.injective`。変数名は画面に合わせてください。"
  exact Function.Injective.countable e.symm.injective

NewTheorem Function.Injective.countable TextII.countablyInfiniteOfCountable

Conclusion "証明完了。ここで確認した内容を次の問題でも利用します。\n\n### 証明の流れとLeanの対応\n1. 仮定を分解し、必要な証人や条件を取り出す。 自然数からαへの全単射を取り出します。 Lean：`rcases h with ⟨e⟩`\n2. 得られた証明を現在の結論に適用する。 逆向きの単射によって可算性を得ます。 Lean：`exact Function.Injective.countable e.symm.injective`"
