import Game.Topics.NaturalConstruction

open Set

World "NaturalConstruction"
Level 26
Title "演習25.1(4)準備：後者の元も ω に属する"

Introduction "演習25.1(4)準備：後者の元も ω に属する。仮定と証明目標を確認しましょう。"

/-- 演習25.1(4)準備：後者の元も ω に属する。 -/
Statement {U : Type*} (E : U → U → Prop) (z : U) (s : U → U) (I : Set U) (hs : TextII.SuccMapSpec E s) (n : U) (hn : n ∈ TextII.omegaOf z s I) (ih : ∀ x : U, E x n → x ∈ TextII.omegaOf z s I) : ∀ x : U, E x (s n) → x ∈ TextII.omegaOf z s I := by
  Hint "後者の任意の元を取ります。"
  Hint (hidden := true) "入力例：`intro x hx`。変数名は画面に合わせてください。"
  intro x hx
  Hint "元の集合の元か元の集合自身かに分けます。"
  Hint (hidden := true) "入力例：`rcases (hs n x).mp hx with hm | heq`。変数名は画面に合わせてください。"
  rcases (hs n x).mp hx with hm | heq
  Hint "元の集合の元の場合は帰納法の仮定を使います。"
  Hint (hidden := true) "入力例：`exact ih x hm`。変数名は画面に合わせてください。"
  exact ih x hm
  Hint "集合自身に等しい場合は n に置き換えます。"
  Hint (hidden := true) "入力例：`rw [heq]`。変数名は画面に合わせてください。"
  rw [heq]
  Hint "n は ω に属すると仮定されています。"
  Hint (hidden := true) "入力例：`exact hn`。変数名は画面に合わせてください。"
  exact hn

NewTheorem TextII.omegaMembersBase

Conclusion "演習25.1(4)準備：後者の元も ω に属するを証明できました。\n\n### 証明の流れとLeanの対応\n1. 仮定を置くか、任意の対象を固定する。 後者の任意の元を取ります。 Lean：`intro x hx`\n2. 仮定を分解し、必要な証人や条件を取り出す。 元の集合の元か元の集合自身かに分けます。 Lean：`rcases (hs n x).mp hx with hm | heq`\n3. 得られた証明を現在の結論に適用する。 元の集合の元の場合は帰納法の仮定を使います。 Lean：`exact ih x hm`\n4. 等式または同値を用いて書き換える。 集合自身に等しい場合は n に置き換えます。 Lean：`rw [heq]`\n5. 得られた証明を現在の結論に適用する。 n は ω に属すると仮定されています。 Lean：`exact hn`"
