import Game.Topics.ZFCAxioms

open Set

World "ZFCAxioms"
Level 24
Title "無限と分出から空集合を得る"

Introduction "この無限公理の表現では分出を使わなくても空集合の存在が得られます。ここでは教科書の別の構成経路を確認します。"

/-- 無限と分出から空集合を得る。 -/
Statement {U : Type*} (E : U → U → Prop) (hInf : TextII.InfinityAxiom E) (hSep : TextII.SeparationFor E (fun x => x ≠ x)) : ∃ e : U, TextII.EmptySpec E e := by
  Hint "出発点となる対象 I を取り出します。"
  Hint (hidden := true) "入力例：`rcases hInf with ⟨I, e, he, heI, hStep⟩`。変数名は画面に合わせてください。"
  rcases hInf with ⟨I, e, he, heI, hStep⟩
  Hint "I に分出を適用して空集合を得ます。"
  Hint (hidden := true) "入力例：`exact TextII.emptyExistsFromSeparation E I hSep`。変数名は画面に合わせてください。"
  exact TextII.emptyExistsFromSeparation E I hSep

NewTheorem TextII.emptyExistsFromSeparation TextII.infinityFirstSuccessor

Conclusion "無限と分出から空集合を得るを証明できました。\n\n### 証明の流れとLeanの対応\n1. 仮定を分解し、必要な証人や条件を取り出す。 出発点となる対象 I を取り出します。 Lean：`rcases hInf with ⟨I, e, he, heI, hStep⟩`\n2. 得られた証明を現在の結論に適用する。 I に分出を適用して空集合を得ます。 Lean：`exact TextII.emptyExistsFromSeparation E I hSep`"
