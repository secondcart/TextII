import Game.Topics.UncountableSets

open Set
open scoped Topology BigOperators

World "UncountableSets"
Level 44
Title "総仕上げ：自然数の冪集合は非可算"

Introduction "
二値列で true になる位置を集めれば自然数の部分集合です。逆に各番号が集合に入るかどうかを並べれば列が復元できます。

否定の中身を仮定したとき、どの事実と両立しなくなるかを探してください。
"

/-- 総仕上げ：自然数の冪集合は非可算。 -/
Statement : ¬ Countable (Set ℕ) := by
  Hint (strict := true) "0–1無限列から自然数の部分集合への全単射は特に単射です。"
  Hint (hidden := true) (strict := true) "入力例　`exact TextII.notCountableOfInj TextII.bitsSetEquiv TextII.bitsSetEquiv.injective TextII.bitSeqNotCountable`"
  exact TextII.notCountableOfInj TextII.bitsSetEquiv TextII.bitsSetEquiv.injective TextII.bitSeqNotCountable

Conclusion "
### 証明を振り返る
自然数の部分集合をすべて列挙できるなら、対応する二値無限列もすべて列挙できてしまいます。対角線論法の結論に反するので冪集合は非可算です。
"
