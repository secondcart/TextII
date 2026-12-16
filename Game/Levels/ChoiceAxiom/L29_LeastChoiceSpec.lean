import Game.Topics.ChoiceAxiom

open Set

World "ChoiceAxiom"
Level 29
Title "整列順序の最小元による選択：証人の性質"

Introduction "整列順序があれば各非空集合から最小元を選ぶ規則が得られます。ただしこの Lean 定義は Classical.choose を使います。ZF 上の選択公理の導出を公理依存性まで再現するものではありません。"

/-- 整列順序の最小元による選択：証人の性質。 -/
Statement {ι α : Type*} (r : α → α → Prop) (hw : TextII.HasLeastMembers r) (A : ι → Set α) (hA : ∀ i, (A i).Nonempty) (i : ι) : TextII.leastChoice r hw A hA i ∈ A i ∧ ∀ x ∈ A i, r (TextII.leastChoice r hw A hA i) x := by
  Hint "最小元の存在命題から選んだ証人の所属と最小性を取り出します。"
  Hint (hidden := true) "入力例：`exact Classical.choose_spec (hw (A i) (hA i))`。変数名は画面に合わせてください。"
  exact Classical.choose_spec (hw (A i) (hA i))

NewDefinition TextII.leastChoice
NewTheorem TextII.properThreeMaximal

Conclusion "整列順序の最小元による選択：証人の性質を証明できました。\n\n### 証明の流れとLeanの対応\n1. 得られた証明を現在の結論に適用する。 最小元の存在命題から選んだ証人の所属と最小性を取り出します。 Lean：`exact Classical.choose_spec (hw (A i) (hA i))`"
