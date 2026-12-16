import Game.Topics.CompositionQuotients

World "CompositionQuotients"
Level 8
Title "中間集合の反例：合成は全単射"

Introduction "
第14回の oneToTwo と twoToOne を再利用します。Unit は一元型です。
"

/-- 中間集合の反例：合成は全単射。 -/
Statement : Function.Bijective (TextII.twoToOne ∘ TextII.oneToTwo) := by
  Hint (strict := true) "単射性と全射性を分けます。"
  Hint (hidden := true) (strict := true) "入力例　`constructor`"
  constructor
  Hint (strict := true) "単射性の仮定を導入します。"
  Hint (hidden := true) (strict := true) "入力例　`intro a b hab`"
  intro a b hab
  Hint (strict := true) "Unit の元 {a} の場合分けをします。"
  Hint (hidden := true) (strict := true) "入力例　`cases {a}`"
  cases a
  Hint (strict := true) "Unit の元 {b} の場合分けをします。"
  Hint (hidden := true) (strict := true) "入力例　`cases {b}`"
  cases b
  Hint (strict := true) "両者は同じ元です。"
  Hint (hidden := true) (strict := true) "入力例　`rfl`"
  rfl
  Hint (strict := true) "任意の出力 c を取ります。"
  Hint (hidden := true) (strict := true) "入力例　`intro c`"
  intro c
  Hint (strict := true) "Unit の唯一の元の場合に帰着します。"
  Hint (hidden := true) (strict := true) "入力例　`cases {c}`"
  cases c
  Hint (strict := true) "証人 () とその等号を与えます。"
  Hint (hidden := true) (strict := true) "入力例　`exact ⟨(), rfl⟩`"
  exact ⟨(), rfl⟩

NewTheorem TextII.exercise16_2

Conclusion "
### 証明を振り返る
一元の型から二元の型を経て元に戻る合成は恒等写像です。途中の型の大きさが違っていても、合成だけを見れば全単射になります。
"
