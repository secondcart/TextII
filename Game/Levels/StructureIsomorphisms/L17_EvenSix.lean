import Game.Topics.StructureIsomorphisms

open Set

World "StructureIsomorphisms"
Level 17
Title "偶数の部分型に元を作る"

Introduction "
整数の中から偶数だけを取り出すと、どんなデータが一つの元になるでしょうか。

`TextII.EvenInt` は整数と、それがある整数の 2 倍だという証明の組です。`Nonempty` を示すには一組あれば十分です。
"

/-- 偶数の部分型に元を作る。 -/
Statement : Nonempty TextII.EvenInt := by
  Hint "偶数を一つ選んで値を入れ、偶数であることを残しましょう。"
  Hint (hidden := true) "入力例　`refine ⟨⟨6, ?_⟩⟩`"
  refine ⟨⟨6, ?_⟩⟩
  Hint "選んだ値はどの整数の 2 倍でしょうか。"
  Hint (hidden := true) "入力例　`refine ⟨3, ?_⟩`"
  refine ⟨3, ?_⟩
  Hint "選んだ倍率で等式が成り立つことを計算します。"
  Hint (hidden := true) "入力例　`norm_num`"
  norm_num

NewDefinition TextII.EvenInt
NewTheorem TextII.inverseMonotone

Conclusion "
### 証明を振り返る
例えば 6 は 3 の 2 倍です。部分型の元 `x` からは、`x.val` で整数を、`x.property` で偶数であることの証明を取り出せます。
"
