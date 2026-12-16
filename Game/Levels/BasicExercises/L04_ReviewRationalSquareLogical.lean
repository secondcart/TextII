import Game.Topics.BasicExercises

open Set

World "BasicExercises"
Level 4
Title "有理数解の不存在の二つの表現"

Introduction "
対象を先に固定するのか、条件を満たす対象を自分で選ぶのかを確認します。量化の順序が変わると、どの変数を選び方に使えるかも変わります。

ここで証明するのは二つの翻訳の論理的同値性であり、平方根2の無理性そのものではありません。
"

/-- 有理数解の不存在の二つの表現。 -/
Statement : (¬ ∃ x : ℚ, x ^ 2 = 2) ↔ (∀ x : ℚ, x ^ 2 ≠ 2) := by
  Hint (strict := true) "同値を二方向に分けます。最初は `(¬∃ x, x ^ 2 = 2) → ∀ (x : ℚ), x ^ 2 ≠ 2` です。"
  Hint (hidden := true) (strict := true) "入力例　`constructor`"
  constructor
  Hint (strict := true) "解が存在しないと仮定して、任意の解候補を取ります。"
  Hint (hidden := true) (strict := true) "入力例　`intro h x hx`"
  intro h x hx
  Hint (strict := true) "存在命題の証人を組み立てると矛盾します。"
  Hint (hidden := true) (strict := true) "入力例　`exact {h} ⟨{x}, {hx}⟩`"
  exact h ⟨x, hx⟩
  Hint (strict := true) "どの有理数も解でないと仮定します。"
  Hint (hidden := true) (strict := true) "入力例　`intro h he`"
  intro h he
  Hint (strict := true) "存在命題から証人を取り出します。"
  Hint (hidden := true) (strict := true) "入力例　`rcases {he} with ⟨x, hx⟩`"
  rcases he with ⟨x, hx⟩
  Hint (strict := true) "その証人について全称命題を適用します。"
  Hint (hidden := true) (strict := true) "入力例　`exact {h} {x} {hx}`"
  exact h x hx

NewTheorem TextII.reviewSmallerPositive

Conclusion "
### 紙の証明
有理数解が存在しなければ、任意に選んだ有理数の平方が 2 に等しいことはない。逆にどの有理数も条件を満たさなければ、解の存在を仮定してその解を代入すると矛盾する。
"
