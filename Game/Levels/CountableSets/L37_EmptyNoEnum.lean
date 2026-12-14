import Game.Topics.CountableSets

open Set

World "CountableSets"
Level 37
Title "空集合には自然数からの写像がない"

Introduction "空集合には自然数からの写像がない。各段階で仮定とゴールの対応を確認しましょう。"

/-- 空集合には自然数からの写像がない。 -/
Statement : ¬ Nonempty (ℕ → Fin 0) := by
  Hint "写像が存在すると仮定します。"
  intro h
  Hint "写像を取り出します。"
  rcases h with ⟨e⟩
  Hint "0の出力は存在しない型の元になり矛盾します。"
  exact Fin.elim0 (e 0)

NewTheorem TextII.countableIffEnumeration

Conclusion "証明完了。ここで確認した内容を次の問題でも利用します。"
