import Game.Topics.NaiveSetTheory

open Set

World "NaiveSetTheory"
Level 17
Title "補充演習A：R(A)はAの部分集合"

Introduction "補充演習A：R(A)はAの部分集合。仮定と目標の意味を一つずつ確かめましょう。"

/-- 補充演習A：R(A)はAの部分集合。 -/
Statement {U : Type*} (E : U → U → Prop) (A R : U) (hR : TextII.BoundedRussellSpec E A R) : TextII.ObjectSubset E R A := by
  Hint "R に属する任意の対象 x を取ります。"
  Hint (hidden := true) "入力例：`intro x hx`。変数名は画面に合わせてください。"
  intro x hx
  Hint (strict := true) "限定された所属条件の順方向を適用します。"
  Hint (hidden := true) "入力例：`have h : E x A ∧ ¬ E x x := (hR x).mp hx`。変数名は画面に合わせてください。"
  have h : E x A ∧ ¬ E x x := (hR x).mp hx
  Hint "連言の第一成分が A への所属です。"
  Hint (hidden := true) "入力例：`exact h.1`。変数名は画面に合わせてください。"
  exact h.1

NewDefinition TextII.ObjectSubset

Conclusion "補充演習A：R(A)はAの部分集合を証明できました。\n\n### 証明の流れとLeanの対応\n1. 仮定を置くか、任意の対象を固定する。 R に属する任意の対象 x を取ります。 Lean：`intro x hx`\n2. 後で利用する中間結果を証明する。 限定された所属条件の順方向を適用します。 Lean：`have h : E x A ∧ ¬ E x x := (hR x).mp hx`\n3. 得られた証明を現在の結論に適用する。 連言の第一成分が A への所属です。 Lean：`exact h.1`"
