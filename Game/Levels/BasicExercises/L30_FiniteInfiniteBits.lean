import Game.Topics.BasicExercises

open Set

World "BasicExercises"
Level 30
Title "有限列全体と無限列全体の違い"

Introduction "長さに上限がない有限列全体と、一つの列自体が無限に続く無限列全体は異なります。"

/-- 有限列全体と無限列全体の違い。 -/
Statement : Countable (List Bool) ∧ ¬ Countable TextII.BitSeq := by
  Hint "有限列と無限列の二つの主張に分けます。"
  Hint (hidden := true) "入力例：`constructor`。変数名は画面に合わせてください。"
  constructor
  Hint "有限列の符号化を利用した定理です。"
  Hint (hidden := true) "入力例：`exact TextII.binaryListsCountable`。変数名は画面に合わせてください。"
  exact TextII.binaryListsCountable
  Hint "第20ワールドの対角線論法の結果です。"
  Hint (hidden := true) "入力例：`exact TextII.bitSeqNotCountable`。変数名は画面に合わせてください。"
  exact TextII.bitSeqNotCountable

NewTheorem TextII.binaryListsCountable

Conclusion "この問題をクリアしました。どの仮定をどこで使ったか振り返りましょう。\n\n### 証明の流れとLeanの対応\n1. 結論を構成する条件を個別に示す。 有限列と無限列の二つの主張に分けます。 Lean：`constructor`\n2. 得られた証明を現在の結論に適用する。 有限列の符号化を利用した定理です。 Lean：`exact TextII.binaryListsCountable`\n3. 得られた証明を現在の結論に適用する。 第20ワールドの対角線論法の結果です。 Lean：`exact TextII.bitSeqNotCountable`"
