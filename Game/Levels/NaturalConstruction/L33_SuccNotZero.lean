import Game.Topics.NaturalConstruction

open Set

World "NaturalConstruction"
Level 33
Title "Peanoの性質：後者は0にならない"

Introduction "Peanoの性質：後者は0にならない。仮定と証明目標を確認しましょう。"

/-- Peanoの性質：後者は0にならない。 -/
Statement {U : Type*} (E : U → U → Prop) (z : U) (s : U → U) (hz : TextII.EmptySpec E z) (hs : TextII.SuccMapSpec E s) (x : U) : s x ≠ z := by
  Hint "後者が0に等しいと仮定します。"
  Hint (hidden := true) "入力例：`intro h`。変数名は画面に合わせてください。"
  intro h
  Hint (strict := true) "集合自身は後者に属します。"
  Hint (hidden := true) "入力例：`have hx : E x (s x) := TextII.selfMemSucc E s hs x`。変数名は画面に合わせてください。"
  have hx : E x (s x) := TextII.selfMemSucc E s hs x
  Hint "後者を0に置き換えます。"
  Hint (hidden := true) "入力例：`rw [h] at hx`。変数名は画面に合わせてください。"
  rw [h] at hx
  Hint "0には元がないため矛盾します。"
  Hint (hidden := true) "入力例：`exact hz x hx`。変数名は画面に合わせてください。"
  exact hz x hx

NewTheorem TextII.natSuccessor

Conclusion "Peanoの性質：後者は0にならないを証明できました。\n\n### 証明の流れとLeanの対応\n1. 仮定を置くか、任意の対象を固定する。 後者が0に等しいと仮定します。 Lean：`intro h`\n2. 後で利用する中間結果を証明する。 集合自身は後者に属します。 Lean：`have hx : E x (s x) := TextII.selfMemSucc E s hs x`\n3. 等式または同値を用いて書き換える。 後者を0に置き換えます。 Lean：`rw [h] at hx`\n4. 得られた証明を現在の結論に適用する。 0には元がないため矛盾します。 Lean：`exact hz x hx`"
