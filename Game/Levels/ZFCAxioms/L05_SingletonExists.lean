import Game.Topics.ZFCAxioms

open Set

World "ZFCAxioms"
Level 5
Title "対の公理から一元集合の存在"

Introduction "
E x A を「x は A に属する」と読みます。外延性は同じ元を持つ二つの対象を同一視し、対の公理は指定した二つの対象から集合を作ることを認めます。

同じ対象 a を二回指定します。
"

/-- 対の公理から一元集合の存在。 -/
Statement {U : Type*} (E : U → U → Prop) (hPair : TextII.PairAxiom E) (a : U) : ∃ C : U, ∀ x : U, E x C ↔ x = a := by
  Hint (strict := true) "同じ対象 {a} を二回指定します。"
  Hint (hidden := true) (strict := true) "入力例　`rcases {hPair} {a} {a} with ⟨C, hC⟩`"
  rcases hPair a a with ⟨C, hC⟩
  Hint (strict := true) "得られた {C} を証人とします。"
  Hint (hidden := true) (strict := true) "入力例　`refine ⟨{C}, ?_⟩`"
  refine ⟨C, ?_⟩
  Hint (strict := true) "任意の対象の所属条件を確認します。"
  Hint (hidden := true) (strict := true) "入力例　`intro x`"
  intro x
  Hint (strict := true) "同値を二方向に分けます。最初は `{E} {x} {C} → {x} = {a}` です。"
  Hint (hidden := true) (strict := true) "入力例　`constructor`"
  constructor
  Hint (strict := true) "{C} に属する場合を考えます。"
  Hint (hidden := true) (strict := true) "入力例　`intro hx`"
  intro hx
  Hint (strict := true) "対の二つの候補はともに {a} です。どちらの等式もそのまま結論に使えます。"
  Hint (hidden := true) (strict := true) "入力例　`exact (({hC} {x}).mp {hx}).elim id id`"
  exact ((hC x).mp hx).elim id id
  Hint (strict := true) "逆方向では {x} = {a} を仮定します。"
  Hint (hidden := true) (strict := true) "入力例　`intro hx`"
  intro hx
  Hint (strict := true) "対の所属条件の逆方向を適用します。"
  Hint (hidden := true) (strict := true) "入力例　`exact ({hC} {x}).mpr (Or.inl {hx})`"
  exact (hC x).mpr (Or.inl hx)

NewTheorem TextII.pairMembers

Conclusion "
### 紙の証明
対の公理で二つの対象を両方とも a に取ります。得られた C について、x が C に属することは x = a または x = a と同値です。どちらを選んでも条件は x = a なので、C は求める一元集合です。
"
