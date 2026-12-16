import Game.Topics.CantorTheorem

open Set

universe cantorU

World "CantorTheorem"
Level 7
Title "対角集合は写像の像に含まれない"

Introduction "
もし D がある f(a) と一致したら、a が D に入ることと入らないことが同値になります。まずこの論理的な矛盾を切り出しましょう。

ここで示すのは `TextII.cantorDiagonal f ∉ range f` です。
"

/-- 対角集合は写像の像に含まれない。 -/
Statement {α : Type*} (f : α → Set α) : TextII.cantorDiagonal f ∉ Set.range f := by
  Hint (strict := true) "像への所属を仮定します。"
  Hint (hidden := true) (strict := true) "入力例　`intro h`"
  intro h
  Hint (strict := true) "像の定義により原像 a とその等式 ha を取り出します。"
  Hint (hidden := true) (strict := true) "入力例　`rcases {h} with ⟨a, ha⟩`"
  rcases h with ⟨a, ha⟩
  Hint (strict := true) "直前の不一致の定理に、等式の向きを反転して適用します。"
  Hint (hidden := true) (strict := true) "入力例　`exact TextII.cantorDiagonalNe {f} {a} {ha}.symm`"
  exact TextII.cantorDiagonalNe f a ha.symm

NewTheorem TextII.cantorDiagonalNe TextII.cantorMissingRange

Conclusion "
### 証明を振り返る
対角集合が像に入るなら、それに写る入力が一つは存在します。どの入力についても値が異なると分かったので、そのような証人はありません。
"
