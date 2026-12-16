import Game.Topics.NaturalConstruction

open Set

World "NaturalConstruction"
Level 37
Title "通常の自然数：後者は0にならない"

Introduction "通常の自然数：後者は0にならない。仮定と証明目標を確認しましょう。"

/-- 通常の自然数：後者は0にならない。 -/
Statement (n : ℕ) : Nat.succ n ≠ 0 := by
  Hint "教材用モデルに先ほどの定理を適用します。"
  Hint (hidden := true) "入力例：`exact TextII.succNotZero TextII.natMem 0 Nat.succ TextII.natEmpty TextII.natSuccessor n`。変数名は画面に合わせてください。"
  exact TextII.succNotZero TextII.natMem 0 Nat.succ TextII.natEmpty TextII.natSuccessor n

NewTheorem TextII.succInjectiveOfFoundation

Conclusion "通常の自然数：後者は0にならないを証明できました。\n\n### 証明の流れとLeanの対応\n1. 得られた証明を現在の結論に適用する。 教材用モデルに先ほどの定理を適用します。 Lean：`exact TextII.succNotZero TextII.natMem 0 Nat.succ TextII.natEmpty TextII.natSuccessor n`"
