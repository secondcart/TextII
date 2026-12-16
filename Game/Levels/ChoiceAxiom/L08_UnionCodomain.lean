import Game.Topics.ChoiceAxiom

open Set

World "ChoiceAxiom"
Level 8
Title "終域を和集合に変更する"

Introduction "終域を和集合に変更する。仮定と証明目標を確認しましょう。"

/-- 終域を和集合に変更する。 -/
Statement {ι α : Type*} (A : ι → Set α) (c : ι → α) (hc : TextII.IsChoiceFunction A c) (i : ι) : (TextII.intoChoiceUnion A c hc i).val ∈ A i := by
  Hint "部分型の値を取り出すと元の選択関数の値です。"
  Hint (hidden := true) "入力例：`change c i ∈ A i`。変数名は画面に合わせてください。"
  change c i ∈ A i
  Hint "選択関数の条件がそのまま使えます。"
  Hint (hidden := true) "入力例：`exact hc i`。変数名は画面に合わせてください。"
  exact hc i

NewDefinition TextII.intoChoiceUnion
NewTheorem TextII.choiceInUnion

Conclusion "終域を和集合に変更するを証明できました。\n\n### 証明の流れとLeanの対応\n1. 定義上等しい具体的な式に読み替える。 部分型の値を取り出すと元の選択関数の値です。 Lean：`change c i ∈ A i`\n2. 得られた証明を現在の結論に適用する。 選択関数の条件がそのまま使えます。 Lean：`exact hc i`"
