import Game.Topics.NumberConstruction

open Set

World "NumberConstruction"
Level 45
Title "有理数の切断：非空"

Introduction "
有理数 r より小さい数の集合を考えます。切断の四条件は、空でないこと、全体でないこと、下に閉じること、最大元を持たないことです。

式を整理して `r - 1 < r` という形で考えてみましょう。
"

/-- 有理数の切断：非空。 -/
Statement (r : ℚ) : (TextII.rationalCut r).Nonempty := by
  Hint (strict := true) "境目より1小さい元を選びます。"
  Hint (hidden := true) (strict := true) "入力例　`refine ⟨{r} - 1, ?_⟩`"
  refine ⟨r - 1, ?_⟩
  Hint (strict := true) "所属を不等式にします。目標を定義の中身で読み替えます。"
  Hint (hidden := true) (strict := true) "入力例　`change {r} - 1 < {r}`"
  change r - 1 < r
  Hint (strict := true) "不等式を証明します。"
  Hint (hidden := true) (strict := true) "入力例　`linarith`"
  linarith

NewDefinition TextII.rationalCut
NewTheorem TextII.constNotRel

Conclusion "
### 紙の証明
r がどの有理数であっても r−1 はやはり有理数で、r より真に小さい。したがって r−1 はこの切断の元であり、空でないことが分かる。
"
