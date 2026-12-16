import Game.Topics.NaturalConstruction

open Set

World "NaturalConstruction"
Level 34
Title "後者が等しく元が異なるなら所属が成立する"

Introduction "後者が等しく元が異なるなら所属が成立する。仮定と証明目標を確認しましょう。"

/-- 後者が等しく元が異なるなら所属が成立する。 -/
Statement {U : Type*} (E : U → U → Prop) (s : U → U) (hs : TextII.SuccMapSpec E s) (x y : U) (h : s x = s y) (hne : x ≠ y) : E x y := by
  Hint (strict := true) "x は自身の後者に属します。"
  Hint (hidden := true) "入力例：`have hx : E x (s x) := TextII.selfMemSucc E s hs x`。変数名は画面に合わせてください。"
  have hx : E x (s x) := TextII.selfMemSucc E s hs x
  Hint "後者の等号を利用します。"
  Hint (hidden := true) "入力例：`rw [h] at hx`。変数名は画面に合わせてください。"
  rw [h] at hx
  Hint "後者の所属条件を二つの場合に分けます。"
  Hint (hidden := true) "入力例：`rcases (hs y x).mp hx with hm | heq`。変数名は画面に合わせてください。"
  rcases (hs y x).mp hx with hm | heq
  Hint "元の集合への所属なら結論です。"
  Hint (hidden := true) "入力例：`exact hm`。変数名は画面に合わせてください。"
  exact hm
  Hint "x と y が等しい場合は仮定に矛盾します。"
  Hint (hidden := true) "入力例：`exact False.elim (hne heq)`。変数名は画面に合わせてください。"
  exact False.elim (hne heq)

NewTheorem TextII.succNotZero

Conclusion "後者が等しく元が異なるなら所属が成立するを証明できました。\n\n### 証明の流れとLeanの対応\n1. 後で利用する中間結果を証明する。 x は自身の後者に属します。 Lean：`have hx : E x (s x) := TextII.selfMemSucc E s hs x`\n2. 等式または同値を用いて書き換える。 後者の等号を利用します。 Lean：`rw [h] at hx`\n3. 仮定を分解し、必要な証人や条件を取り出す。 後者の所属条件を二つの場合に分けます。 Lean：`rcases (hs y x).mp hx with hm | heq`\n4. 得られた証明を現在の結論に適用する。 元の集合への所属なら結論です。 Lean：`exact hm`\n5. 得られた証明を現在の結論に適用する。 x と y が等しい場合は仮定に矛盾します。 Lean：`exact False.elim (hne heq)`"
