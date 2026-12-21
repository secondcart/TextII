import Game.Topics.CompositionQuotients

World "CompositionQuotients"
Level 8
Title "中間集合の反例：合成は全単射"

Introduction "
第7問からさらに、二つの写像がそれぞれ全単射だと言えるでしょうか。第14回の `TextII.oneToTwo` と `TextII.twoToOne` を使って、まず `Unit → Bool` と `Bool → Unit` を続けた合成を調べます。
"

/-- 中間集合の反例：合成は全単射。 -/
Statement : Function.Bijective (TextII.twoToOne ∘ TextII.oneToTwo) := by
  Hint "単射性と全射性を分けます。"
  Hint (hidden := true) "入力例　`constructor`"
  constructor
  Hint "単射性の仮定を導入します。"
  Hint (hidden := true) "入力例　`intro a b hab`"
  intro a b hab
  Hint "`Unit` の元 {a} の場合分けをします。"
  Hint (hidden := true) "入力例　`cases {a}`"
  cases a
  Hint "`Unit` の元 {b} の場合分けをします。"
  Hint (hidden := true) "入力例　`cases {b}`"
  cases b
  Hint "両者は同じ元です。"
  Hint (hidden := true) "入力例　`rfl`"
  rfl
  Hint "任意の出力 c を取ります。"
  Hint (hidden := true) "入力例　`intro c`"
  intro c
  Hint "`Unit` の唯一の元の場合に帰着します。"
  Hint (hidden := true) "入力例　`cases {c}`"
  cases c
  Hint "出発点の型にはいくつの元がありますか。その元を送った値も確認します。"
  Hint (hidden := true) "入力例　`exact ⟨(), rfl⟩`"
  exact ⟨(), rfl⟩

NewTheorem TextII.compBijectiveParts

Conclusion "
### 証明を振り返る
一元の型から二元の型を経て元に戻る合成は恒等写像です。途中の型の大きさが違っていても、合成だけを見れば全単射になります。
"
