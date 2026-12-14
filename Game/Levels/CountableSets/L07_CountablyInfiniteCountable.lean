import Game.Topics.CountableSets

open Set

World "CountableSets"
Level 7
Title "可算無限なら可算"

Introduction "可算無限なら可算。各段階で仮定とゴールの対応を確認しましょう。"

/-- 可算無限なら可算。 -/
Statement (α : Type*) (h : TextII.CountablyInfinite α) : Countable α := by
  Hint "自然数からαへの全単射を取り出します。"
  rcases h with ⟨e⟩
  Hint "逆向きの単射によって可算性を得ます。"
  exact Function.Injective.countable e.symm.injective

NewTheorem Function.Injective.countable TextII.countablyInfiniteOfCountable

Conclusion "証明完了。ここで確認した内容を次の問題でも利用します。"
