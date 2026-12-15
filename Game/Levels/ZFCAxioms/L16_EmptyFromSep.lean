import Game.Topics.ZFCAxioms

open Set

World "ZFCAxioms"
Level 16
Title "分出から空集合の存在"

Introduction "分出から空集合の存在。どの仮定が必要かを確認しながら証明しましょう。"

/-- 分出から空集合の存在。 -/
Statement {U : Type*} (E : U → U → Prop) (A : U) (hSep : TextII.SeparationFor E (fun x => x ≠ x)) : ∃ e : U, TextII.EmptySpec E e := by
  Hint "x が自分と異なるという条件で分出します。"
  rcases hSep A with ⟨e, he⟩
  Hint "e を空集合の候補にします。"
  refine ⟨e, ?_⟩
  Hint "任意の x が e に属すると仮定します。"
  intro x hx
  Hint "所属条件の第二成分を取り出します。"
  have hn : x ≠ x := ((he x).mp hx).2
  Hint "反射律と矛盾するので e に元はありません。"
  exact hn rfl

NewTheorem TextII.diffExists

Conclusion "分出から空集合の存在を証明できました。"
