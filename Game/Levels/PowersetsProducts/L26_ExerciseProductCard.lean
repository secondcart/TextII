import Game.Topics.PowersetsProducts

World "PowersetsProducts"
Level 26
Title "演習9.7(1)：直積の要素数"

Introduction "元の集合の要素数は 3 と 2 です。直積の要素数の公式を再利用します。"

/-- 演習9.7(1)：直積の要素数。表示された命題を証明してください。 -/
Statement : (TextII.exerciseA.product TextII.exerciseB).card = 6 := by
  Hint "直積の要素数の公式に続く等号を  で残します。"
  Hint (hidden := true) "直積の要素数の公式に続く等号を `refine` で残します。"
  refine (Finset.card_product TextII.exerciseA TextII.exerciseB).trans ?_
  Hint "残った具体的な積の等号を計算します。"
  Hint (hidden := true) "入力例：`decide`。変数名は画面に合わせてください。"
  decide

Conclusion "3 × 2 = 6 です。別解として decide でも計算できます。\n\n### 証明の流れとLeanの対応\n1. 現在のゴールに対応する証明操作を行う。 Lean：`refine (Finset.card_product TextII.exerciseA TextII.exerciseB).trans ?_`\n2. 決定可能な命題を計算で確認する。 残った具体的な積の等号を計算します。 Lean：`decide`"
