import Game.Topics.CountableSets

open Set

World "CountableSets"
Level 54
Title "任意演習19.9-C：可算和による有理数の可算性"

Introduction "任意演習19.9-C：可算和による有理数の可算性。各段階で仮定とゴールの対応を確認しましょう。"

/-- 任意演習19.9-C：可算和による有理数の可算性。 -/
Statement : Countable ℚ := by
  Hint "正の分母を添字とする可算和を利用します。"
  have h := TextII.countableUnion TextII.denominatorRow TextII.denominatorRowCountable
  Hint "和集合を全体集合に書き換えます。"
  rw [TextII.denominatorUnion] at h
  Hint "全体集合の可算性から型の可算性を得ます。"
  exact Set.countable_univ_iff.mp h

NewTheorem Set.countable_univ_iff TextII.denominatorUnion

Conclusion "証明完了。ここで確認した内容を次の問題でも利用します。"
