import Game.Topics.NumberConstruction

open Set

World "NumberConstruction"
Level 49
Title "四条件を組み合わせる"

Introduction "
有理数 r より小さい数の集合を考えます。切断の四条件は、空でないこと、全体でないこと、下に閉じること、最大元を持たないことです。

ここで示すのは `TextII.IsCut (TextII.rationalCut r)` です。
"

/-- 四条件を組み合わせる。 -/
Statement (r : ℚ) : TextII.IsCut (TextII.rationalCut r) := by
  Hint (strict := true) "切断の四条件に分けます。"
  Hint (hidden := true) (strict := true) "入力例　`refine ⟨?_, ?_, ?_, ?_⟩`"
  refine ⟨?_, ?_, ?_, ?_⟩
  Hint (strict := true) "目標は `(TextII.rationalCut {r}).Nonempty` です。空でないことを示します。"
  Hint (hidden := true) (strict := true) "入力例　`exact TextII.rationalCutNonempty {r}`"
  exact TextII.rationalCutNonempty r
  Hint (strict := true) "全体ではないことを示します。"
  Hint (hidden := true) (strict := true) "入力例　`exact TextII.rationalCutProper {r}`"
  exact TextII.rationalCutProper r
  Hint (strict := true) "下方に閉じていることを使います。"
  Hint (hidden := true) (strict := true) "入力例　`exact TextII.rationalCutDownward {r}`"
  exact TextII.rationalCutDownward r
  Hint (strict := true) "どの元にもそれより大きい元があり、最大元を持ちません。"
  Hint (hidden := true) (strict := true) "入力例　`exact TextII.rationalCutLarger {r}`"
  exact TextII.rationalCutLarger r

NewDefinition TextII.IsCut
NewTheorem TextII.rationalCutLarger

Conclusion "
### 紙の証明
r 未満の有理数の集合は r−1 を含むが r は含まない。より小さい元もやはり r 未満であり、任意の元と r の中点を取ればさらに大きい元が得られる。以上で切断の四条件がそろう。
"
