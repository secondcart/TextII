import Game.Topics.ZFCAxioms

open Set

World "ZFCAxioms"
Level 4
Title "対の公理：二つの元を集める"

Introduction "
E x A を「x は A に属する」と読みます。外延性は同じ元を持つ二つの対象を同一視し、対の公理は指定した二つの対象から集合を作ることを認めます。

対の公理が作るのは順序対ではなく、a と b を元として持つ集合です。
"

/-- 対の公理：二つの元を集める。 -/
Statement {U : Type*} (E : U → U → Prop) (hPair : TextII.PairAxiom E) (a b : U) : ∃ C : U, E a C ∧ E b C := by
  Hint (strict := true) "対の公理から対象 C と所属条件を取り出します。"
  Hint (hidden := true) (strict := true) "入力例　`rcases {hPair} {a} {b} with ⟨C, hC⟩`"
  rcases hPair a b with ⟨C, hC⟩
  Hint (strict := true) "{C} を証人として選びます。"
  Hint (hidden := true) (strict := true) "入力例　`refine ⟨{C}, ?_⟩`"
  refine ⟨C, ?_⟩
  Hint (strict := true) "二つの所属を証明します。"
  Hint (hidden := true) (strict := true) "入力例　`constructor`"
  constructor
  Hint (strict := true) "{a} は左側の等号を満たします。"
  Hint (hidden := true) (strict := true) "入力例　`exact ({hC} {a}).mpr (Or.inl rfl)`"
  exact (hC a).mpr (Or.inl rfl)
  Hint (strict := true) "{b} は右側の等号を満たします。"
  Hint (hidden := true) (strict := true) "入力例　`exact ({hC} {b}).mpr (Or.inr rfl)`"
  exact (hC b).mpr (Or.inr rfl)

NewDefinition TextII.PairAxiom

Conclusion "
### 証明を振り返る
対の公理は、指定した二対象のどちらかに等しいものだけを元とする集合の存在を保証します。二対象が同じ場合も使えます。
"
