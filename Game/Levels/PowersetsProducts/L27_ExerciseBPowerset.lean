import Game.Topics.PowersetsProducts

World "PowersetsProducts"
Level 27
Title "B の冪集合を列挙する"

Introduction "
B の元は 4 と 5 です。今度は順序対ではなく、B の全ての部分集合を数えます。

まず手で候補を挙げてから、有限個の計算で予想を確かめます。
"

/-- B の冪集合を列挙する。 -/
Statement : TextII.exerciseB.powerset = ({∅, {4}, {5}, {4, 5}} : Finset (Finset ℕ)) := by
  Hint (strict := true) "四つの部分集合からなる有限集合との等号を確認します。"
  Hint (hidden := true) (strict := true) "入力例　`decide`"
  decide

Conclusion "
### 紙の証明
B の元は 4 と 5 です。どちらも選ばない、4 だけを選ぶ、5 だけを選ぶ、両方を選ぶ、の四通りがすべてです。空集合と B 自身も部分集合に含まれます。
"
