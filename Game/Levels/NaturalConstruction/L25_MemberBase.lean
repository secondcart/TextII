import Game.Topics.NaturalConstruction

open Set

World "NaturalConstruction"
Level 25
Title "演習25.1(4)準備：0 の元はすべて ω に属する"

Introduction "演習25.1(4)準備：0 の元はすべて ω に属する。仮定と証明目標を確認しましょう。"

/-- 演習25.1(4)準備：0 の元はすべて ω に属する。 -/
Statement {U : Type*} (E : U → U → Prop) (z : U) (s : U → U) (I : Set U) (hz : TextII.EmptySpec E z) : ∀ x : U, E x z → x ∈ TextII.omegaOf z s I := by
  Hint "0 の元を取ると仮定します。"
  Hint (hidden := true) "入力例：`intro x hx`。変数名は画面に合わせてください。"
  intro x hx
  Hint "0 には元がないので矛盾から結論が従います。"
  Hint (hidden := true) "入力例：`exact False.elim (hz x hx)`。変数名は画面に合わせてください。"
  exact False.elim (hz x hx)

NewTheorem TextII.omegaInduction

Conclusion "演習25.1(4)準備：0 の元はすべて ω に属するを証明できました。\n\n### 証明の流れとLeanの対応\n1. 仮定を置くか、任意の対象を固定する。 0 の元を取ると仮定します。 Lean：`intro x hx`\n2. 得られた証明を現在の結論に適用する。 0 には元がないので矛盾から結論が従います。 Lean：`exact False.elim (hz x hx)`"
