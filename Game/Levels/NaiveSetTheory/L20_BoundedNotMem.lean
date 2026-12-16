import Game.Topics.NaiveSetTheory

open Set

World "NaiveSetTheory"
Level 20
Title "演習22.1(2)：R(A)はAの元ではない"

Introduction "演習22.1(2)：R(A)はAの元ではない。仮定と目標の意味を一つずつ確かめましょう。"

/-- 演習22.1(2)：R(A)はAの元ではない。 -/
Statement {U : Type*} (E : U → U → Prop) (A R : U) (hR : TextII.BoundedRussellSpec E A R) : ¬ E R A := by
  Hint "R が A の元だと仮定します。"
  Hint (hidden := true) "入力例：`intro hRA`。変数名は画面に合わせてください。"
  intro hRA
  Hint (strict := true) "前問に追加仮定を渡して自己所属とその否定の同値を得ます。"
  Hint (hidden := true) "入力例：`have hi : E R R ↔ ¬ E R R := TextII.boundedRussellIff E A R hR hRA`。変数名は画面に合わせてください。"
  have hi : E R R ↔ ¬ E R R := TextII.boundedRussellIff E A R hR hRA
  Hint "命題とその否定の同値は矛盾です。"
  Hint (hidden := true) "入力例：`exact TextII.cantorNotIffNot (E R R) hi`。変数名は画面に合わせてください。"
  exact TextII.cantorNotIffNot (E R R) hi

NewTheorem TextII.boundedRussellIff

Conclusion "否定されたのは R の存在ではなく R が A に属するという追加仮定です。\n\n### 証明の流れとLeanの対応\n1. 仮定を置くか、任意の対象を固定する。 R が A の元だと仮定します。 Lean：`intro hRA`\n2. 後で利用する中間結果を証明する。 前問に追加仮定を渡して自己所属とその否定の同値を得ます。 Lean：`have hi : E R R ↔ ¬ E R R := TextII.boundedRussellIff E A R hR hRA`\n3. 得られた証明を現在の結論に適用する。 命題とその否定の同値は矛盾です。 Lean：`exact TextII.cantorNotIffNot (E R R) hi`"
