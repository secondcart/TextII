import Game.Topics.Quantifiers

World "Quantifiers"
Level 7
Title "制限付き存在量化：正で平方が4"

Introduction "
今度は候補が集合に属することも証明する必要があります。-2も平方は4ですが正ではありません。
"

/-- 制限付き存在量化：正で平方が4。 -/
Statement : ∃ x ∈ ({x : ℝ | 0 < x}), x ^ 2 = 4 := by
  Hint (strict := true) "二乗すると 4 になる二つの数のうち、正の方を選びます。所属と等式を両方示します。"
  Hint (hidden := true) (strict := true) "入力例　`refine ⟨2, ?_, ?_⟩`"
  refine ⟨2, ?_, ?_⟩
  Hint (strict := true) "選んだ数が指定された集合に入る条件を、正であるという不等式に戻します。"
  Hint (hidden := true) (strict := true) "入力例　`change 0 < (2 : ℝ)`"
  change 0 < (2 : ℝ)
  Hint (strict := true) "選んだ 2 は確かに 0 より大きい数です。"
  Hint (hidden := true) (strict := true) "入力例　`norm_num`"
  norm_num
  Hint (strict := true) "残る等式では、選んだ 2 を二乗して 4 と比較します。"
  Hint (hidden := true) (strict := true) "入力例　`norm_num`"
  norm_num

Conclusion "
### 証明を振り返る
2 は正で、2² = 4 です。−2 も等式は満たしますが、指定された集合には入りません。範囲を限った存在命題では、証人がその範囲に入ることも必要です。
"
