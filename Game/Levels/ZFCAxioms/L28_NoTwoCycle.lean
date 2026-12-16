import Game.Topics.ZFCAxioms

open Set

World "ZFCAxioms"
Level 28
Title "二つの集合の所属循環は存在しない"

Introduction "
正則性を二元集合 C に適用して、どちらの元も C と交わってしまうことから矛盾を導きます。x と y が異なるという仮定は不要です。
"

/-- 二つの集合の所属循環は存在しない。 -/
Statement {U : Type*} (E : U → U → Prop) (hPair : TextII.PairAxiom E) (hFound : TextII.FoundationAxiom E) (x y : U) : ¬ (E x y ∧ E y x) := by
  Hint (strict := true) "互いに所属すると仮定します。"
  Hint (hidden := true) (strict := true) "入力例　`intro h`"
  intro h
  Hint (strict := true) "二つの所属を取り出します。"
  Hint (hidden := true) (strict := true) "入力例　`rcases {h} with ⟨hxy, hyx⟩`"
  rcases h with ⟨hxy, hyx⟩
  Hint (strict := true) "対の公理で {x} と {y} からなる C を作ります。"
  Hint (hidden := true) (strict := true) "入力例　`rcases {hPair} {x} {y} with ⟨C, hC⟩`"
  rcases hPair x y with ⟨C, hC⟩
  Hint (strict := true) "{x} が {C} に属することを示します。途中で使う `{E} {x} {C}` を先に示しましょう。"
  Hint (hidden := true) (strict := true) "入力例　`have hxC : {E} {x} {C} := ({hC} {x}).mpr (Or.inl rfl)`"
  have hxC : E x C := (hC x).mpr (Or.inl rfl)
  Hint (strict := true) "{y} が {C} に属することを示します。途中で使う `{E} {y} {C}` を先に示しましょう。"
  Hint (hidden := true) (strict := true) "入力例　`have hyC : {E} {y} {C} := ({hC} {y}).mpr (Or.inr rfl)`"
  have hyC : E y C := (hC y).mpr (Or.inr rfl)
  Hint (strict := true) "{C} に共通の元を持たない元 z を得ます。"
  Hint (hidden := true) (strict := true) "入力例　`rcases {hFound} {C} ⟨{x}, {hxC}⟩ with ⟨z, hzC, hz⟩`"
  rcases hFound C ⟨x, hxC⟩ with ⟨z, hzC, hz⟩
  Hint (strict := true) "{z} は {x} または {y} です。"
  Hint (hidden := true) (strict := true) "入力例　`rcases ({hC} {z}).mp {hzC} with hzx | hzy`"
  rcases (hC z).mp hzC with hzx | hzy
  Hint (strict := true) "正則性公理から得た条件で、{z} を今特定した元に置き換えましょう。"
  Hint (hidden := true) (strict := true) "入力例　`rw [{hzx}] at {hz}`"
  rw [hzx] at hz
  Hint (strict := true) "{y} が {x} と {C} の両方に属するため矛盾します。"
  Hint (hidden := true) (strict := true) "入力例　`exact {hz} {y} {hyx} {hyC}`"
  exact hz y hyx hyC
  Hint (strict := true) "正則性公理から得た条件で、{z} を今特定した元に置き換えましょう。"
  Hint (hidden := true) (strict := true) "入力例　`rw [{hzy}] at {hz}`"
  rw [hzy] at hz
  Hint (strict := true) "{x} が {y} と {C} の両方に属するため矛盾します。"
  Hint (hidden := true) (strict := true) "入力例　`exact {hz} {x} {hxy} {hxC}`"
  exact hz x hxy hxC

NewTheorem TextII.noSelfMembership

Conclusion "
### 紙の証明
x と y が互いに相手に属すと仮定し、対の公理でこの二つからなる集合 C を作る。C のどちらの元も、相手を C と共有する。これは C と元を共有しない元を要求する正則性公理に反する。
"
