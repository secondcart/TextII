import Game.Topics.ZFCAxioms

open Set

World "ZFCAxioms"
Level 23
Title "無限公理：後者について閉じていること"

Introduction "無限公理：後者について閉じていること。どの仮定が必要かを確認しながら証明しましょう。"

/-- 無限公理：後者について閉じていること。 -/
Statement {U : Type*} (E : U → U → Prop) (hInf : TextII.InfinityAxiom E) : ∃ I e s : U, TextII.EmptySpec E e ∧ E e I ∧ E s I ∧ TextII.SuccessorSpec E e s := by
  Hint "帰納的な対象とその条件を取り出します。"
  Hint (hidden := true) "入力例：`rcases hInf with ⟨I, e, he, heI, hStep⟩`。変数名は画面に合わせてください。"
  rcases hInf with ⟨I, e, he, heI, hStep⟩
  Hint "空集合 e に後者の存在条件を適用します。"
  Hint (hidden := true) "入力例：`rcases hStep e heI with ⟨s, hsI, hs⟩`。変数名は画面に合わせてください。"
  rcases hStep e heI with ⟨s, hsI, hs⟩
  Hint "最初の二つの段階と所属条件をまとめます。"
  Hint (hidden := true) "入力例：`exact ⟨I, e, s, he, heI, hsI, hs⟩`。変数名は画面に合わせてください。"
  exact ⟨I, e, s, he, heI, hsI, hs⟩

NewTheorem TextII.infinityGivesEmpty

Conclusion "無限公理：後者について閉じていることを証明できました。\n\n### 証明の流れとLeanの対応\n1. 仮定を分解し、必要な証人や条件を取り出す。 帰納的な対象とその条件を取り出します。 Lean：`rcases hInf with ⟨I, e, he, heI, hStep⟩`\n2. 仮定を分解し、必要な証人や条件を取り出す。 空集合 e に後者の存在条件を適用します。 Lean：`rcases hStep e heI with ⟨s, hsI, hs⟩`\n3. 得られた証明を現在の結論に適用する。 最初の二つの段階と所属条件をまとめます。 Lean：`exact ⟨I, e, s, he, heI, hsI, hs⟩`"
