import Game.Topics.ZFCAxioms

open Set

World "ZFCAxioms"
Level 28
Title "演習23.1(3)：二つの集合の所属循環は存在しない"

Introduction "正則性を二元集合 C に適用して、どちらの元も C と交わってしまうことから矛盾を導きます。x と y が異なるという仮定は不要です。"

/-- 演習23.1(3)：二つの集合の所属循環は存在しない。 -/
Statement {U : Type*} (E : U → U → Prop) (hPair : TextII.PairAxiom E) (hFound : TextII.FoundationAxiom E) (x y : U) : ¬ (E x y ∧ E y x) := by
  Hint "互いに所属すると仮定します。"
  Hint (hidden := true) "入力例：`intro h`。変数名は画面に合わせてください。"
  intro h
  Hint "二つの所属を取り出します。"
  Hint (hidden := true) "入力例：`rcases h with ⟨hxy, hyx⟩`。変数名は画面に合わせてください。"
  rcases h with ⟨hxy, hyx⟩
  Hint "対の公理で x と y からなる C を作ります。"
  Hint (hidden := true) "入力例：`rcases hPair x y with ⟨C, hC⟩`。変数名は画面に合わせてください。"
  rcases hPair x y with ⟨C, hC⟩
  Hint (strict := true) "x が C に属することを示します。"
  Hint (hidden := true) "入力例：`have hxC : E x C := (hC x).mpr (Or.inl rfl)`。変数名は画面に合わせてください。"
  have hxC : E x C := (hC x).mpr (Or.inl rfl)
  Hint (strict := true) "y が C に属することを示します。"
  Hint (hidden := true) "入力例：`have hyC : E y C := (hC y).mpr (Or.inr rfl)`。変数名は画面に合わせてください。"
  have hyC : E y C := (hC y).mpr (Or.inr rfl)
  Hint "C に共通の元を持たない元 z を得ます。"
  Hint (hidden := true) "入力例：`rcases hFound C ⟨x, hxC⟩ with ⟨z, hzC, hz⟩`。変数名は画面に合わせてください。"
  rcases hFound C ⟨x, hxC⟩ with ⟨z, hzC, hz⟩
  Hint "z は x または y です。"
  Hint (hidden := true) "入力例：`rcases (hC z).mp hzC with hzx | hzy`。変数名は画面に合わせてください。"
  rcases (hC z).mp hzC with hzx | hzy
  Hint "第一の場合、z を x に置き換えます。"
  Hint (hidden := true) "入力例：`subst z`。変数名は画面に合わせてください。"
  subst z
  Hint "y が x と C の両方に属するため矛盾します。"
  Hint (hidden := true) "入力例：`exact hz y hyx hyC`。変数名は画面に合わせてください。"
  exact hz y hyx hyC
  Hint "第二の場合、z を y に置き換えます。"
  Hint (hidden := true) "入力例：`subst z`。変数名は画面に合わせてください。"
  subst z
  Hint "x が y と C の両方に属するため矛盾します。"
  Hint (hidden := true) "入力例：`exact hz x hxy hxC`。変数名は画面に合わせてください。"
  exact hz x hxy hxC

NewTheorem TextII.noSelfMembership

Conclusion "演習23.1(3)：二つの集合の所属循環は存在しないを証明できました。\n\n### 証明の流れとLeanの対応\n1. 仮定を置くか、任意の対象を固定する。 互いに所属すると仮定します。 Lean：`intro h`\n2. 仮定を分解し、必要な証人や条件を取り出す。 二つの所属を取り出します。 Lean：`rcases h with ⟨hxy, hyx⟩`\n3. 仮定を分解し、必要な証人や条件を取り出す。 対の公理で x と y からなる C を作ります。 Lean：`rcases hPair x y with ⟨C, hC⟩`\n4. 後で利用する中間結果を証明する。 x が C に属することを示します。 Lean：`have hxC : E x C := (hC x).mpr (Or.inl rfl)`\n5. 後で利用する中間結果を証明する。 y が C に属することを示します。 Lean：`have hyC : E y C := (hC y).mpr (Or.inr rfl)`\n6. 仮定を分解し、必要な証人や条件を取り出す。 C に共通の元を持たない元 z を得ます。 Lean：`rcases hFound C ⟨x, hxC⟩ with ⟨z, hzC, hz⟩`\n7. 仮定を分解し、必要な証人や条件を取り出す。 z は x または y です。 Lean：`rcases (hC z).mp hzC with hzx | hzy`\n8. 等しい対象を置き換える。 第一の場合、z を x に置き換えます。 Lean：`subst z`\n9. 得られた証明を現在の結論に適用する。 y が x と C の両方に属するため矛盾します。 Lean：`exact hz y hyx hyC`\n10. 等しい対象を置き換える。 第二の場合、z を y に置き換えます。 Lean：`subst z`\n11. 得られた証明を現在の結論に適用する。 x が y と C の両方に属するため矛盾します。 Lean：`exact hz x hxy hxC`"
