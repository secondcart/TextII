import Game.Topics.NaturalConstruction

open Set

World "NaturalConstruction"
Level 37
Title "自然数のモデルで後者が 0 にならないことを示す"

Introduction "
第33問の一般論を `ℕ` に適用しましょう。第31・32問は、空性と後者の条件のどちらをそれぞれ保証していましたか。
"

/-- 自然数のモデルで後者が 0 にならないことを示す。 -/
Statement (n : ℕ) : Nat.succ n ≠ 0 := by
  Hint "第33問の `TextII.succNotZero` に `TextII.natMem`、0、`Nat.succ` と第31・32問の証明を渡します。"
  Hint (hidden := true) "入力例　`exact TextII.succNotZero TextII.natMem 0 Nat.succ TextII.natEmpty TextII.natSuccessor {n}`"
  exact TextII.succNotZero TextII.natMem 0 Nat.succ TextII.natEmpty TextII.natSuccessor n

Conclusion "
### 証明を振り返る
第31問で 0 の空性、第32問で `Nat.succ` の所属条件を確かめました。第33問にこの二つを渡すと、どの自然数の後者も 0 とは異なることが分かります。
"
