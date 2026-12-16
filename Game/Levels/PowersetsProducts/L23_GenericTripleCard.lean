import Game.Topics.PowersetsProducts

World "PowersetsProducts"
Level 23
Title "発展：相異なる三元の冪集合の要素数"

Introduction "
具体的な Letter から任意の型 α へ一般化します。等号が決定可能で、a,b,c が相異なるという仮定を使います。今回は三元集合の要素数に関する Mathlib の定理を利用します。
"

/-- 発展：相異なる三元の冪集合の要素数。 -/
Statement {α : Type*} [DecidableEq α] (a b c : α) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) : ({a, b, c} : Finset α).powerset.card = 8 := by
  Hint (strict := true) "三つの非等号を連言に組み立て、元の有限集合の要素数が 3 だと示します。"
  Hint (hidden := true) (strict := true) "入力例　`have hcard : (\{{a}, {b}, {c}} : Finset {α}).card = 3 := Finset.card_triple_eq_three_iff.mpr ⟨{hab}, {hac}, {hbc}⟩`"
  have hcard : ({a, b, c} : Finset α).card = 3 := Finset.card_triple_eq_three_iff.mpr ⟨hab, hac, hbc⟩
  Hint (strict := true) "冪集合の要素数の公式と {hcard} を使い、2^3 = 8 を計算します。"
  Hint (hidden := true) (strict := true) "入力例　`norm_num [TextII.powersetCard, {hcard}]`"
  norm_num [TextII.powersetCard, hcard]

NewTheorem Finset.card_triple_eq_three_iff

Conclusion "
### 証明を振り返る
三つの元が相異なるので、各元を含めるかどうかは独立に選べます。選び方は 2³ = 8 通りで、どれも異なる部分集合を与えます。
"
