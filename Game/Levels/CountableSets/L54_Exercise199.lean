import Game.Topics.CountableSets

open Set

World "CountableSets"
Level 54
Title "任意演習19.9-C：可算和による有理数の可算性"

Introduction "任意演習19.9-C：可算和による有理数の可算性。各段階で仮定とゴールの対応を確認しましょう。"

/-- 任意演習19.9-C：可算和による有理数の可算性。 -/
Statement : Countable ℚ := by
  Hint (strict := true) "正の分母を添字とする可算和を利用します。"
  Hint (hidden := true) "入力例：`have h := TextII.countableUnion TextII.denominatorRow TextII.denominatorRowCountable`。変数名は画面に合わせてください。"
  have h := TextII.countableUnion TextII.denominatorRow TextII.denominatorRowCountable
  Hint "和集合を全体集合に書き換えます。"
  Hint (hidden := true) "入力例：`rw [TextII.denominatorUnion] at h`。変数名は画面に合わせてください。"
  rw [TextII.denominatorUnion] at h
  Hint "全体集合の可算性から型の可算性を得ます。"
  Hint (hidden := true) "入力例：`exact Set.countable_univ_iff.mp h`。変数名は画面に合わせてください。"
  exact Set.countable_univ_iff.mp h

NewTheorem Set.countable_univ_iff TextII.denominatorUnion

Conclusion "証明完了。ここで確認した内容を次の問題でも利用します。\n\n### 証明の流れとLeanの対応\n1. 後で利用する中間結果を証明する。 正の分母を添字とする可算和を利用します。 Lean：`have h := TextII.countableUnion TextII.denominatorRow TextII.denominatorRowCountable`\n2. 等式または同値を用いて書き換える。 和集合を全体集合に書き換えます。 Lean：`rw [TextII.denominatorUnion] at h`\n3. 得られた証明を現在の結論に適用する。 全体集合の可算性から型の可算性を得ます。 Lean：`exact Set.countable_univ_iff.mp h`"
