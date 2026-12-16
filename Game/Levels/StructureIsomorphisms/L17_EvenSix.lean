import Game.Topics.StructureIsomorphisms

open Set

World "StructureIsomorphisms"
Level 17
Title "部分型の元を構成する"

Introduction "
整数 n を偶数 2n に送ります。値を偶数の部分型に入れるには偶数である証明が必要です。二つの値を比べるときには整数の等式に戻せます。

ここで示すのは `Nonempty TextII.EvenInt` です。
"

/-- 部分型の元を構成する。 -/
Statement : Nonempty TextII.EvenInt := by
  Hint (strict := true) "値6とその性質を含む部分型の元を証人とします。"
  Hint (hidden := true) (strict := true) "入力例　`refine ⟨⟨6, ?_⟩⟩`"
  refine ⟨⟨6, ?_⟩⟩
  Hint (strict := true) "6は2の3倍なので、証人3を指定します。"
  Hint (hidden := true) (strict := true) "入力例　`refine ⟨3, ?_⟩`"
  refine ⟨3, ?_⟩
  Hint (strict := true) "数値を計算します。"
  Hint (hidden := true) (strict := true) "入力例　`norm_num`"
  norm_num

NewDefinition TextII.EvenInt
NewTheorem TextII.inverseMonotone

Conclusion "
### 証明を振り返る
6 = 2 × 3 なので、整数 6 とこの等式の証明を組にすれば偶数の型の元になります。これで型が空でないことも分かります。
"
