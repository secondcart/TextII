import Game.Topics.NaturalConstruction

open Set

World "NaturalConstruction"
Level 37
Title "通常の自然数：後者は0にならない"

Introduction "
後者の等式から元の等式を導きます。元が異なると仮定したまま、どちらの元も相手の後者に入るという条件を使ってみましょう。

ここで示すのは `n.succ ≠ 0` です。
"

/-- 通常の自然数：後者は0にならない。 -/
Statement (n : ℕ) : Nat.succ n ≠ 0 := by
  Hint (strict := true) "教材用モデルに先ほどの定理を適用します。"
  Hint (hidden := true) (strict := true) "入力例　`exact TextII.succNotZero TextII.natMem 0 Nat.succ TextII.natEmpty TextII.natSuccessor {n}`"
  exact TextII.succNotZero TextII.natMem 0 Nat.succ TextII.natEmpty TextII.natSuccessor n

NewTheorem TextII.succInjectiveOfFoundation

Conclusion "
### 証明を振り返る
通常の自然数でも 0 は後続数として作れません。これは集合による模型で確かめた「後者は空でない」に対応します。
"
