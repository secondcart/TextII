import Game.Topics.EquivalenceRelations

World "EquivalenceRelations"
Level 25
Title "商型：同値でない代表元は異なる"

Introduction "商型で等しいと仮定し、代表元が合同だと導いて矛盾させます。"

/-- 商型：同値でない代表元は異なる。表示された命題を証明してください。 -/
Statement : TextII.q3 1 ≠ TextII.q3 2 := by
  Hint "二つの商の元が等しいと仮定します。"
  intro h
  Hint "q3 を展開します。"
  change Quotient.mk (TextII.modSetoid 3) 1 = Quotient.mk (TextII.modSetoid 3) 2 at h
  Hint "商の等号から合同関係を導きます。"
  have hr : TextII.modRel 3 1 2 := Quotient.exact h
  Hint "1-2=3*k を満たす整数を取り出します。"
  rcases hr with ⟨k, hk⟩
  Hint "このような整数は存在しません。"
  omega

NewTheorem Quotient.exact

Conclusion "Quotient.exact は商型の等号から代表元の同値性を取り出します。"
