import Game.Topics.ZFCAxioms

open Set

World "ZFCAxioms"
Level 4
Title "対の公理で二つの対象を集める"

Introduction "
二つの対象 `a` と `b` をともに元に持つ集合は、何があれば作れるでしょうか。対の公理は、元がちょうどこの二つの候補に限られる集合の存在を保証します。
"

/-- 対の公理で二つの対象を集める。 -/
Statement {U : Type*} (E : U → U → Prop) (hPair : TextII.PairAxiom E) (a b : U) : ∃ C : U, E a C ∧ E b C := by
  Hint (strict := true) "`{hPair}` に二つの候補を指定し、対とその所属条件を取り出します。"
  Hint (hidden := true) (strict := true) "入力例　`rcases {hPair} {a} {b} with ⟨C, hC⟩`"
  rcases hPair a b with ⟨C, hC⟩
  Hint "得た対 `{C}` を、二つの所属を確かめる集合にしましょう。"
  Hint (hidden := true) "入力例　`refine ⟨{C}, ?_⟩`"
  refine ⟨C, ?_⟩
  Hint "一つ目の所属と二つ目の所属を別々に示します。"
  Hint (hidden := true) "入力例　`constructor`"
  constructor
  Hint "`{hC}` の逆向きを使います。`{a}` 自身の等号は選言のどちらに現れますか。"
  Hint (hidden := true) "入力例　`exact ({hC} {a}).mpr (Or.inl rfl)`"
  exact (hC a).mpr (Or.inl rfl)
  Hint "今度は `{b}` 自身の等号を使える側を選びます。"
  Hint (hidden := true) "入力例　`exact ({hC} {b}).mpr (Or.inr rfl)`"
  exact (hC b).mpr (Or.inr rfl)

NewDefinition TextII.PairAxiom

NewTheorem TextII.pairMembers
DisabledTheorem TextII.pairMembers

Conclusion "
### 証明を振り返る
対の公理から得た `C` には、`a = a` によって `a` が、`b = b` によって `b` が入ります。`a ≠ b` は仮定していません。
"
