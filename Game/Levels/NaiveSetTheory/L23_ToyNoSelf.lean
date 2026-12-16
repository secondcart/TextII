import Game.Topics.NaiveSetTheory

open Set

World "NaiveSetTheory"
Level 23
Title "具体例：二つの対象に自己所属はない"

Introduction "具体例：二つの対象に自己所属はない。仮定と目標の意味を一つずつ確かめましょう。"

/-- 具体例：二つの対象に自己所属はない。 -/
Statement (x : Bool) : ¬ TextII.toyMem x x := by
  Hint "false と true の場合に分け、定義と Bool の等号を簡約します。"
  Hint (hidden := true) "入力例：`cases x <;> simp [TextII.toyMem]`。変数名は画面に合わせてください。"
  cases x <;> simp [TextII.toyMem]


Conclusion "具体例：二つの対象に自己所属はないを証明できました。\n\n### 証明の流れとLeanの対応\n1. 現在のゴールに対応する証明操作を行う。 false と true の場合に分け、定義と Bool の等号を簡約します。 Lean：`cases x <;> simp [TextII.toyMem]`"
