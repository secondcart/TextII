import Game.Topics.PowersetsProducts

World "PowersetsProducts"
Level 27
Title "演習9.7(2)：B の冪集合を列挙する"

Introduction "B の元は 4 と 5 です。今度は順序対ではなく、B の全ての部分集合を数えます。"

/-- 演習9.7(2)：B の冪集合を列挙する。表示された命題を証明してください。 -/
Statement : TextII.exerciseB.powerset = ({∅, {4}, {5}, {4, 5}} : Finset (Finset ℕ)) := by
  Hint "四つの部分集合からなる有限集合との等号を  で確認します。"
  Hint (hidden := true) "四つの部分集合からなる有限集合との等号を `decide` で確認します。"
  decide

Conclusion "元は順序対ではなく有限集合です。\n\n### 証明の流れとLeanの対応\n1. 決定可能な命題を計算で確認する。 Lean：`decide`"
