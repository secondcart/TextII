import Game.Topics.UncountableSets

open Set
open scoped Topology BigOperators

World "UncountableSets"
Level 44
Title "総仕上げ：自然数の冪集合は非可算"

Introduction "総仕上げ：自然数の冪集合は非可算。仮定とゴールの対応を一つずつ確認しましょう。"

/-- 総仕上げ：自然数の冪集合は非可算。 -/
Statement : ¬ Countable (Set ℕ) := by
  Hint "0–1無限列から自然数の部分集合への全単射は特に単射です。"
  exact TextII.notCountableOfInj TextII.bitsSetEquiv TextII.bitsSetEquiv.injective TextII.bitSeqNotCountable


Conclusion "第20ワールドの総仕上げです。次は任意の集合に対するCantorの定理へ進みます。"
