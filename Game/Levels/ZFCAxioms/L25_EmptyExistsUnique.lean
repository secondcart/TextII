import Game.Topics.ZFCAxioms

open Set

World "ZFCAxioms"
Level 25
Title "補充演習：空集合の一意存在"

Introduction "補充演習：空集合の一意存在。どの仮定が必要かを確認しながら証明しましょう。"

/-- 補充演習：空集合の一意存在。 -/
Statement {U : Type*} (E : U → U → Prop) (hExt : TextII.Extensional E) (hInf : TextII.InfinityAxiom E) (hSep : TextII.SeparationFor E (fun x => x ≠ x)) : ∃! e : U, TextII.EmptySpec E e := by
  Hint "無限と分出から存在する空集合を取り出します。"
  Hint (hidden := true) "入力例：`rcases TextII.emptyViaInfinitySeparation E hInf hSep with ⟨e, he⟩`。変数名は画面に合わせてください。"
  rcases TextII.emptyViaInfinitySeparation E hInf hSep with ⟨e, he⟩
  Hint "証人と条件を指定し、一意性を残します。"
  Hint (hidden := true) "入力例：`refine ⟨e, he, ?_⟩`。変数名は画面に合わせてください。"
  refine ⟨e, he, ?_⟩
  Hint "別の空集合 b を取ります。"
  Hint (hidden := true) "入力例：`intro b hb`。変数名は画面に合わせてください。"
  intro b hb
  Hint "外延性から得た一意性を適用します。"
  Hint (hidden := true) "入力例：`exact TextII.emptyUnique E hExt b e hb he`。変数名は画面に合わせてください。"
  exact TextII.emptyUnique E hExt b e hb he

NewTheorem TextII.emptyViaInfinitySeparation TextII.emptyUnique

Conclusion "補充演習：空集合の一意存在を証明できました。\n\n### 証明の流れとLeanの対応\n1. 仮定を分解し、必要な証人や条件を取り出す。 無限と分出から存在する空集合を取り出します。 Lean：`rcases TextII.emptyViaInfinitySeparation E hInf hSep with ⟨e, he⟩`\n2. 現在のゴールに対応する証明操作を行う。 証人と条件を指定し、一意性を残します。 Lean：`refine ⟨e, he, ?_⟩`\n3. 仮定を置くか、任意の対象を固定する。 別の空集合 b を取ります。 Lean：`intro b hb`\n4. 得られた証明を現在の結論に適用する。 外延性から得た一意性を適用します。 Lean：`exact TextII.emptyUnique E hExt b e hb he`"
