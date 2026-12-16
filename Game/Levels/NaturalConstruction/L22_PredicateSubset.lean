import Game.Topics.NaturalConstruction

open Set

World "NaturalConstruction"
Level 22
Title "性質 P を満たす ω の元を集める"

Introduction "性質 P を満たす ω の元を集める。仮定と証明目標を確認しましょう。"

/-- 性質 P を満たす ω の元を集める。 -/
Statement {U : Type*} (z : U) (s : U → U) (I : Set U) (P : U → Prop) : TextII.omegaPredicate z s I P ⊆ TextII.omegaOf z s I := by
  Hint "性質 P を満たす ω の元を取ります。"
  Hint (hidden := true) "入力例：`intro n hn`。変数名は画面に合わせてください。"
  intro n hn
  Hint "定義の第一条件から ω に属します。"
  Hint (hidden := true) "入力例：`exact hn.1`。変数名は画面に合わせてください。"
  exact hn.1

NewDefinition TextII.omegaPredicate
NewTheorem TextII.omegaInductionSet

Conclusion "性質 P を満たす ω の元を集めるを証明できました。\n\n### 証明の流れとLeanの対応\n1. 仮定を置くか、任意の対象を固定する。 性質 P を満たす ω の元を取ります。 Lean：`intro n hn`\n2. 得られた証明を現在の結論に適用する。 定義の第一条件から ω に属します。 Lean：`exact hn.1`"
