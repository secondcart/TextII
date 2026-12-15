import Game.Topics.BasicExercises

open Set

World "BasicExercises"
Level 30
Title "有限列全体と無限列全体の違い"

Introduction "長さに上限がない有限列全体と、一つの列自体が無限に続く無限列全体は異なります。"

/-- 有限列全体と無限列全体の違い。 -/
Statement : Countable (List Bool) ∧ ¬ Countable TextII.BitSeq := by
  Hint "有限列と無限列の二つの主張に分けます。"
  constructor
  Hint "有限列の符号化を利用した定理です。"
  exact TextII.binaryListsCountable
  Hint "第20ワールドの対角線論法の結果です。"
  exact TextII.bitSeqNotCountable

NewTheorem TextII.binaryListsCountable

Conclusion "この問題をクリアしました。どの仮定をどこで使ったか振り返りましょう。"
