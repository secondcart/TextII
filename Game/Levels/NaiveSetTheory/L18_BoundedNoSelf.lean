import Game.Topics.NaiveSetTheory

open Set

World "NaiveSetTheory"
Level 18
Title "限定されたRussellの対象も自己所属しない"

Introduction "限定されたRussellの対象も自己所属しない。仮定と目標の意味を一つずつ確かめましょう。"

/-- 限定されたRussellの対象も自己所属しない。 -/
Statement {U : Type*} (E : U → U → Prop) (A R : U) (hR : TextII.BoundedRussellSpec E A R) : ¬ E R R := by
  Hint "R が自分自身に属すると仮定します。"
  Hint (hidden := true) "入力例：`intro hRR`。変数名は画面に合わせてください。"
  intro hRR
  Hint (strict := true) "R 自身への所属条件を順方向に適用します。"
  Hint (hidden := true) "入力例：`have h : E R A ∧ ¬ E R R := (hR R).mp hRR`。変数名は画面に合わせてください。"
  have h : E R A ∧ ¬ E R R := (hR R).mp hRR
  Hint "連言の第二成分が仮定と矛盾します。"
  Hint (hidden := true) "入力例：`exact h.2 hRR`。変数名は画面に合わせてください。"
  exact h.2 hRR


Conclusion "この自己所属の否定は限定されたRussellの条件から導いたもので、一般の対象について正則性を仮定したものではありません。\n\n### 証明の流れとLeanの対応\n1. 仮定を置くか、任意の対象を固定する。 R が自分自身に属すると仮定します。 Lean：`intro hRR`\n2. 後で利用する中間結果を証明する。 R 自身への所属条件を順方向に適用します。 Lean：`have h : E R A ∧ ¬ E R R := (hR R).mp hRR`\n3. 得られた証明を現在の結論に適用する。 連言の第二成分が仮定と矛盾します。 Lean：`exact h.2 hRR`"
