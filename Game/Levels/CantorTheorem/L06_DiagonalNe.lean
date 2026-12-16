import Game.Topics.CantorTheorem

open Set

universe cantorU

World "CantorTheorem"
Level 6
Title "対角集合はどの像とも異なる"

Introduction "集合が異なることを示すには、一つの元の所属条件が異なるだけで十分です。ここでは入力 a 自身を使います。"

/-- 対角集合はどの像とも異なる。 -/
Statement {α : Type*} (f : α → Set α) (a : α) : TextII.cantorDiagonal f ≠ f a := by
  Hint "集合が等しいと仮定します。"
  Hint (hidden := true) "入力例：`intro h`。変数名は画面に合わせてください。"
  intro h
  Hint (strict := true) "対角集合の所属条件を取り出します。"
  Hint (hidden := true) "入力例：`have hi : a ∈ TextII.cantorDiagonal f ↔ a ∉ f a := TextII.cantorMemDiagonal f a`。変数名は画面に合わせてください。"
  have hi : a ∈ TextII.cantorDiagonal f ↔ a ∉ f a := TextII.cantorMemDiagonal f a
  Hint "仮定 h を逆方向に使い、右側の f a を対角集合に置き換えます。"
  Hint (hidden := true) "入力例：`rw [← h] at hi`。変数名は画面に合わせてください。"
  rw [← h] at hi
  Hint "所属命題が自身の否定と同値になることはありません。"
  Hint (hidden := true) "入力例：`exact TextII.cantorNotIffNot (a ∈ TextII.cantorDiagonal f) hi`。変数名は画面に合わせてください。"
  exact TextII.cantorNotIffNot (a ∈ TextII.cantorDiagonal f) hi

NewTheorem TextII.cantorMemDiagonal TextII.cantorNotIffNot

Conclusion "対角集合はどの像とも異なるを確認しました。\n\n### 証明の流れとLeanの対応\n1. 仮定を置くか、任意の対象を固定する。 集合が等しいと仮定します。 Lean：`intro h`\n2. 後で利用する中間結果を証明する。 対角集合の所属条件を取り出します。 Lean：`have hi : a ∈ TextII.cantorDiagonal f ↔ a ∉ f a := TextII.cantorMemDiagonal f a`\n3. 等式または同値を用いて書き換える。 仮定 h を逆方向に使い、右側の f a を対角集合に置き換えます。 Lean：`rw [← h] at hi`\n4. 得られた証明を現在の結論に適用する。 所属命題が自身の否定と同値になることはありません。 Lean：`exact TextII.cantorNotIffNot (a ∈ TextII.cantorDiagonal f) hi`"
