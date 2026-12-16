import Game.Topics.PowersetsProducts

World "PowersetsProducts"
Level 28
Title "演習9.7(2)：B の冪集合の要素数"

Introduction "二つの元を持つ B の冪集合には 2^2 = 4 個の部分集合が含まれます。"

/-- 演習9.7(2)：B の冪集合の要素数。表示された命題を証明してください。 -/
Statement : TextII.exerciseB.powerset.card = 4 := by
  Hint "具体的な冪集合の要素数を  で計算します。"
  Hint (hidden := true) "具体的な冪集合の要素数を `decide` で計算します。"
  decide

Conclusion "直積の六個と冪集合の四個は異なる対象を数えています。\n\n### 証明の流れとLeanの対応\n1. 決定可能な命題を計算で確認する。 Lean：`decide`"
