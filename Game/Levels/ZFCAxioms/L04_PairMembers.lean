import Game.Topics.ZFCAxioms

open Set

World "ZFCAxioms"
Level 4
Title "対の公理：二つの元を集める"

Introduction "対の公理が作るのは順序対ではなく、a と b を元として持つ集合です。"

/-- 対の公理：二つの元を集める。 -/
Statement {U : Type*} (E : U → U → Prop) (hPair : TextII.PairAxiom E) (a b : U) : ∃ C : U, E a C ∧ E b C := by
  Hint "対の公理から対象 C と所属条件を取り出します。"
  Hint (hidden := true) "入力例：`rcases hPair a b with ⟨C, hC⟩`。変数名は画面に合わせてください。"
  rcases hPair a b with ⟨C, hC⟩
  Hint "C を証人として選びます。"
  Hint (hidden := true) "入力例：`refine ⟨C, ?_⟩`。変数名は画面に合わせてください。"
  refine ⟨C, ?_⟩
  Hint "二つの所属を証明します。"
  Hint (hidden := true) "入力例：`constructor`。変数名は画面に合わせてください。"
  constructor
  Hint "a は左側の等号を満たします。"
  Hint (hidden := true) "入力例：`exact (hC a).mpr (Or.inl rfl)`。変数名は画面に合わせてください。"
  exact (hC a).mpr (Or.inl rfl)
  Hint "b は右側の等号を満たします。"
  Hint (hidden := true) "入力例：`exact (hC b).mpr (Or.inr rfl)`。変数名は画面に合わせてください。"
  exact (hC b).mpr (Or.inr rfl)

NewDefinition TextII.PairAxiom

Conclusion "対の公理：二つの元を集めるを証明できました。\n\n### 証明の流れとLeanの対応\n1. 仮定を分解し、必要な証人や条件を取り出す。 対の公理から対象 C と所属条件を取り出します。 Lean：`rcases hPair a b with ⟨C, hC⟩`\n2. 現在のゴールに対応する証明操作を行う。 C を証人として選びます。 Lean：`refine ⟨C, ?_⟩`\n3. 結論を構成する条件を個別に示す。 二つの所属を証明します。 Lean：`constructor`\n4. 得られた証明を現在の結論に適用する。 a は左側の等号を満たします。 Lean：`exact (hC a).mpr (Or.inl rfl)`\n5. 得られた証明を現在の結論に適用する。 b は右側の等号を満たします。 Lean：`exact (hC b).mpr (Or.inr rfl)`"
