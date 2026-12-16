import Game.Topics.ChoiceAxiom

open Set

World "ChoiceAxiom"
Level 1
Title "選択関数の条件"

Introduction "集合族 A は添字 i に集合 A i を対応させます。選択関数は各集合に属する元を一つ返します。"

/-- 選択関数の条件。 -/
Statement {ι α : Type*} (A : ι → Set α) (c : ι → α) (hc : TextII.IsChoiceFunction A c) (i : ι) : c i ∈ A i := by
  Hint "選択関数の条件を添字 i に適用します。"
  Hint (hidden := true) "入力例：`exact hc i`。変数名は画面に合わせてください。"
  exact hc i

NewDefinition TextII.IsChoiceFunction

Conclusion "選択関数の条件を証明できました。\n\n### 証明の流れとLeanの対応\n1. 得られた証明を現在の結論に適用する。 選択関数の条件を添字 i に適用します。 Lean：`exact hc i`"
