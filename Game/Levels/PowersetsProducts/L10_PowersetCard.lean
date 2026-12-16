import Game.Topics.PowersetsProducts

World "PowersetsProducts"
Level 10
Title "冪集合の要素数"

Introduction "
有限集合の各元について入れるか入れないかを選ぶと、一つの部分集合が決まります。n 個なら 2^n 通りです。Mathlib の定理を利用し、帰納法による一般証明はここでは扱いません。
"

/-- 冪集合の要素数。 -/
Statement {α : Type*} (A : Finset α) : A.powerset.card = 2 ^ A.card := by
  Hint (strict := true) "必要な仮定をそろえて使えば、結論が目標と一致します。"
  Hint (hidden := true) (strict := true) "入力例　`exact Finset.card_powerset {A}`"
  exact Finset.card_powerset A

NewTheorem Finset.card_powerset

Conclusion "
### 紙の証明
集合の各元について、部分集合に含めるか含めないかを独立に選べます。元が n 個なら選び方は 2 の n 乗通りで、どの部分集合もただ一通りに現れます。
"
