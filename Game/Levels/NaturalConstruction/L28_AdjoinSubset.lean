import Game.Topics.NaturalConstruction

open Set

World "NaturalConstruction"
Level 28
Title "1からの帰納法：0を追加しても ω の部分集合"

Introduction "1からの帰納法：0を追加しても ω の部分集合。仮定と証明目標を確認しましょう。"

/-- 1からの帰納法：0を追加しても ω の部分集合。 -/
Statement {U : Type*} (z : U) (s : U → U) (I : Set U) (A : Set U) (hSub : A ⊆ TextII.positivePart z s I) : TextII.adjoinZero z A ⊆ TextII.omegaOf z s I := by
  Hint "0を加えた集合の元を取ります。"
  Hint (hidden := true) "入力例：`intro x hx`。変数名は画面に合わせてください。"
  intro x hx
  Hint "元の集合 A に属する場合と0の場合に分けます。"
  Hint (hidden := true) "入力例：`rcases hx with ha | heq`。変数名は画面に合わせてください。"
  rcases hx with ha | heq
  Hint "A の元は正の部分に属するので ω に属します。"
  Hint (hidden := true) "入力例：`exact (hSub ha).1`。変数名は画面に合わせてください。"
  exact (hSub ha).1
  Hint "0に等しい場合は0に置き換えます。"
  Hint (hidden := true) "入力例：`rw [heq]`。変数名は画面に合わせてください。"
  rw [heq]
  Hint "ω は0を含みます。"
  Hint (hidden := true) "入力例：`exact TextII.omegaZero z s I`。変数名は画面に合わせてください。"
  exact TextII.omegaZero z s I

NewDefinition TextII.positivePart TextII.adjoinZero
NewTheorem TextII.omegaMembers

Conclusion "1からの帰納法：0を追加しても ω の部分集合を証明できました。\n\n### 証明の流れとLeanの対応\n1. 仮定を置くか、任意の対象を固定する。 0を加えた集合の元を取ります。 Lean：`intro x hx`\n2. 仮定を分解し、必要な証人や条件を取り出す。 元の集合 A に属する場合と0の場合に分けます。 Lean：`rcases hx with ha | heq`\n3. 得られた証明を現在の結論に適用する。 A の元は正の部分に属するので ω に属します。 Lean：`exact (hSub ha).1`\n4. 等式または同値を用いて書き換える。 0に等しい場合は0に置き換えます。 Lean：`rw [heq]`\n5. 得られた証明を現在の結論に適用する。 ω は0を含みます。 Lean：`exact TextII.omegaZero z s I`"
