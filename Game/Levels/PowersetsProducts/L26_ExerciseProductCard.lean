import Game.Topics.PowersetsProducts

World "PowersetsProducts"
Level 26
Title "演習9.7(1)：直積の要素数"

Introduction "元の集合の要素数は 3 と 2 です。直積の要素数の公式を再利用します。"

/-- 演習9.7(1)：直積の要素数。表示された命題を証明してください。 -/
Statement : (TextII.exerciseA.product TextII.exerciseB).card = 6 := by
  Hint "直積の要素数の公式に続く等号を `refine` で残します。"
  refine (Finset.card_product TextII.exerciseA TextII.exerciseB).trans ?_
  Hint "残った具体的な積の等号を計算します。"
  decide

Conclusion "3 × 2 = 6 です。別解として decide でも計算できます。"
