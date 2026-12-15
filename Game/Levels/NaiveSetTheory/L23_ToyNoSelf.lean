import Game.Topics.NaiveSetTheory

open Set

World "NaiveSetTheory"
Level 23
Title "具体例：二つの対象に自己所属はない"

Introduction "具体例：二つの対象に自己所属はない。仮定と目標の意味を一つずつ確かめましょう。"

/-- 具体例：二つの対象に自己所属はない。 -/
Statement (x : Bool) : ¬ TextII.toyMem x x := by
  Hint "false と true の場合に分け、定義と Bool の等号を簡約します。"
  cases x <;> simp [TextII.toyMem]


Conclusion "具体例：二つの対象に自己所属はないを証明できました。"
