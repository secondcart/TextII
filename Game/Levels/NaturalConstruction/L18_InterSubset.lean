import Game.Topics.NaturalConstruction

open Set

World "NaturalConstruction"
Level 18
Title "共通部分は左側の集合の部分集合"

Introduction "
I と K の共通部分が I に含まれることを確認します。共通部分に入るという仮定から何が二つ分かるでしょうか。
"

/-- 共通部分は左側の集合の部分集合。 -/
Statement {U : Type*} (I K : Set U) : I ∩ K ⊆ I := by
  Hint (strict := true) "共通部分の元を取ります。"
  Hint (hidden := true) (strict := true) "入力例　`intro x hx`"
  intro x hx
  Hint (strict := true) "共通部分の所属条件の第一成分を使います。"
  Hint (hidden := true) (strict := true) "入力例　`exact {hx}.1`"
  exact hx.1

NewTheorem TextII.interInductive

Conclusion "
### 紙の証明
共通部分に属する任意の元は I にも K にも属する。その第一の条件を取り出せば I に入ることが分かる。したがって共通部分は I に含まれる。
"
