import Game.Topics.PowersetsProducts

World "PowersetsProducts"
Level 22
Title "演習9.6：三つの元の冪集合の要素数"

Introduction "部分集合を要素数ごとに分類すると 1+3+3+1=8 個です。"

/-- 演習9.6：三つの元の冪集合の要素数。表示された命題を証明してください。 -/
Statement : TextII.letters.powerset.card = 8 := by
  Hint "具体的な有限集合の要素数なので `decide` で計算します。"
  decide

Conclusion "2^3 = 8 とも一致します。"
