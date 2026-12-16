import Game.Topics.NaturalConstruction

open Set

World "NaturalConstruction"
Level 29
Title "1からの帰納法：0を追加した集合は帰納的"

Introduction "1からの帰納法：0を追加した集合は帰納的。仮定と証明目標を確認しましょう。"

/-- 1からの帰納法：0を追加した集合は帰納的。 -/
Statement {U : Type*} (z : U) (s : U → U) (A : Set U) (h1 : s z ∈ A) (hStep : ∀ n ∈ A, s n ∈ A) : TextII.IsInductiveSet z s (TextII.adjoinZero z A) := by
  Hint "0の所属と後者の閉性を証明します。"
  Hint (hidden := true) "入力例：`constructor`。変数名は画面に合わせてください。"
  constructor
  Hint "追加した0は集合に属します。"
  Hint (hidden := true) "入力例：`exact Or.inr rfl`。変数名は画面に合わせてください。"
  exact Or.inr rfl
  Hint "0を加えた集合の元を取ります。"
  Hint (hidden := true) "入力例：`intro n hn`。変数名は画面に合わせてください。"
  intro n hn
  Hint "A の元の場合と0の場合に分けます。"
  Hint (hidden := true) "入力例：`rcases hn with ha | heq`。変数名は画面に合わせてください。"
  rcases hn with ha | heq
  Hint "A の元なら後者も A に属します。"
  Hint (hidden := true) "入力例：`exact Or.inl (hStep n ha)`。変数名は画面に合わせてください。"
  exact Or.inl (hStep n ha)
  Hint "0の場合は後者が1となります。"
  Hint (hidden := true) "入力例：`rw [heq]`。変数名は画面に合わせてください。"
  rw [heq]
  Hint "1は A に属するという仮定を使います。"
  Hint (hidden := true) "入力例：`exact Or.inl h1`。変数名は画面に合わせてください。"
  exact Or.inl h1

NewTheorem TextII.adjoinZeroSubset

Conclusion "1からの帰納法：0を追加した集合は帰納的を証明できました。\n\n### 証明の流れとLeanの対応\n1. 結論を構成する条件を個別に示す。 0の所属と後者の閉性を証明します。 Lean：`constructor`\n2. 得られた証明を現在の結論に適用する。 追加した0は集合に属します。 Lean：`exact Or.inr rfl`\n3. 仮定を置くか、任意の対象を固定する。 0を加えた集合の元を取ります。 Lean：`intro n hn`\n4. 仮定を分解し、必要な証人や条件を取り出す。 A の元の場合と0の場合に分けます。 Lean：`rcases hn with ha | heq`\n5. 得られた証明を現在の結論に適用する。 A の元なら後者も A に属します。 Lean：`exact Or.inl (hStep n ha)`\n6. 等式または同値を用いて書き換える。 0の場合は後者が1となります。 Lean：`rw [heq]`\n7. 得られた証明を現在の結論に適用する。 1は A に属するという仮定を使います。 Lean：`exact Or.inl h1`"
