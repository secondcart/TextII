import Game.Topics.ZFCAxioms

open Set

World "ZFCAxioms"
Level 5
Title "対の公理から一元集合の存在"

Introduction "対の公理から一元集合の存在。どの仮定が必要かを確認しながら証明しましょう。"

/-- 対の公理から一元集合の存在。 -/
Statement {U : Type*} (E : U → U → Prop) (hPair : TextII.PairAxiom E) (a : U) : ∃ C : U, ∀ x : U, E x C ↔ x = a := by
  Hint "同じ対象 a を二回指定します。"
  Hint (hidden := true) "入力例：`rcases hPair a a with ⟨C, hC⟩`。変数名は画面に合わせてください。"
  rcases hPair a a with ⟨C, hC⟩
  Hint "得られた C を証人とします。"
  Hint (hidden := true) "入力例：`refine ⟨C, ?_⟩`。変数名は画面に合わせてください。"
  refine ⟨C, ?_⟩
  Hint "任意の対象の所属条件を確認します。"
  Hint (hidden := true) "入力例：`intro x`。変数名は画面に合わせてください。"
  intro x
  Hint "同値を二方向に分けます。"
  Hint (hidden := true) "入力例：`constructor`。変数名は画面に合わせてください。"
  constructor
  Hint "C に属する場合を考えます。"
  Hint (hidden := true) "入力例：`intro hx`。変数名は画面に合わせてください。"
  intro hx
  Hint "いずれの選言も x = a です。"
  Hint (hidden := true) "入力例：`rcases (hC x).mp hx with ha | ha`。変数名は画面に合わせてください。"
  rcases (hC x).mp hx with ha | ha
  Hint "第一の場合の等号を使います。"
  Hint (hidden := true) "入力例：`exact ha`。変数名は画面に合わせてください。"
  exact ha
  Hint "第二の場合も同じ等号です。"
  Hint (hidden := true) "入力例：`exact ha`。変数名は画面に合わせてください。"
  exact ha
  Hint "逆方向では x = a を仮定します。"
  Hint (hidden := true) "入力例：`intro hx`。変数名は画面に合わせてください。"
  intro hx
  Hint "対の所属条件の逆方向を適用します。"
  Hint (hidden := true) "入力例：`exact (hC x).mpr (Or.inl hx)`。変数名は画面に合わせてください。"
  exact (hC x).mpr (Or.inl hx)

NewTheorem TextII.pairMembers

Conclusion "対の公理から一元集合の存在を証明できました。\n\n### 証明の流れとLeanの対応\n1. 仮定を分解し、必要な証人や条件を取り出す。 同じ対象 a を二回指定します。 Lean：`rcases hPair a a with ⟨C, hC⟩`\n2. 現在のゴールに対応する証明操作を行う。 得られた C を証人とします。 Lean：`refine ⟨C, ?_⟩`\n3. 仮定を置くか、任意の対象を固定する。 任意の対象の所属条件を確認します。 Lean：`intro x`\n4. 結論を構成する条件を個別に示す。 同値を二方向に分けます。 Lean：`constructor`\n5. 仮定を置くか、任意の対象を固定する。 C に属する場合を考えます。 Lean：`intro hx`\n6. 仮定を分解し、必要な証人や条件を取り出す。 いずれの選言も x = a です。 Lean：`rcases (hC x).mp hx with ha | ha`\n7. 得られた証明を現在の結論に適用する。 第一の場合の等号を使います。 Lean：`exact ha`\n8. 得られた証明を現在の結論に適用する。 第二の場合も同じ等号です。 Lean：`exact ha`\n9. 仮定を置くか、任意の対象を固定する。 逆方向では x = a を仮定します。 Lean：`intro hx`\n10. 得られた証明を現在の結論に適用する。 対の所属条件の逆方向を適用します。 Lean：`exact (hC x).mpr (Or.inl hx)`"
