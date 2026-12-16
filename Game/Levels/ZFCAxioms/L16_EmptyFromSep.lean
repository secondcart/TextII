import Game.Topics.ZFCAxioms

open Set

World "ZFCAxioms"
Level 16
Title "分出から空集合の存在"

Introduction "分出から空集合の存在。どの仮定が必要かを確認しながら証明しましょう。"

/-- 分出から空集合の存在。 -/
Statement {U : Type*} (E : U → U → Prop) (A : U) (hSep : TextII.SeparationFor E (fun x => x ≠ x)) : ∃ e : U, TextII.EmptySpec E e := by
  Hint "x が自分と異なるという条件で分出します。"
  Hint (hidden := true) "入力例：`rcases hSep A with ⟨e, he⟩`。変数名は画面に合わせてください。"
  rcases hSep A with ⟨e, he⟩
  Hint "e を空集合の候補にします。"
  Hint (hidden := true) "入力例：`refine ⟨e, ?_⟩`。変数名は画面に合わせてください。"
  refine ⟨e, ?_⟩
  Hint "任意の x が e に属すると仮定します。"
  Hint (hidden := true) "入力例：`intro x hx`。変数名は画面に合わせてください。"
  intro x hx
  Hint (strict := true) "所属条件の第二成分を取り出します。"
  Hint (hidden := true) "入力例：`have hn : x ≠ x := ((he x).mp hx).2`。変数名は画面に合わせてください。"
  have hn : x ≠ x := ((he x).mp hx).2
  Hint "反射律と矛盾するので e に元はありません。"
  Hint (hidden := true) "入力例：`exact hn rfl`。変数名は画面に合わせてください。"
  exact hn rfl

NewTheorem TextII.diffExists

Conclusion "分出から空集合の存在を証明できました。\n\n### 証明の流れとLeanの対応\n1. 仮定を分解し、必要な証人や条件を取り出す。 x が自分と異なるという条件で分出します。 Lean：`rcases hSep A with ⟨e, he⟩`\n2. 現在のゴールに対応する証明操作を行う。 e を空集合の候補にします。 Lean：`refine ⟨e, ?_⟩`\n3. 仮定を置くか、任意の対象を固定する。 任意の x が e に属すると仮定します。 Lean：`intro x hx`\n4. 後で利用する中間結果を証明する。 所属条件の第二成分を取り出します。 Lean：`have hn : x ≠ x := ((he x).mp hx).2`\n5. 得られた証明を現在の結論に適用する。 反射律と矛盾するので e に元はありません。 Lean：`exact hn rfl`"
