import Game.Topics.NaiveSetTheory

open Set

World "NaiveSetTheory"
Level 19
Title "追加仮定の下で自己所属と否定が同値になる"

Introduction "R が A に属するという追加仮定 hRA を用いて、自己所属とその否定の同値を証明します。逆方向で hRA が必要になることを確認しましょう。"

/-- 追加仮定の下で自己所属と否定が同値になる。 -/
Statement {U : Type*} (E : U → U → Prop) (A R : U) (hR : TextII.BoundedRussellSpec E A R) (hRA : E R A) : E R R ↔ ¬ E R R := by
  Hint "同値を二方向の含意に分けます。"
  Hint (hidden := true) "入力例：`constructor`。変数名は画面に合わせてください。"
  constructor
  Hint "まず R が自身に属すると仮定します。"
  Hint (hidden := true) "入力例：`intro hRR`。変数名は画面に合わせてください。"
  intro hRR
  Hint (strict := true) "所属条件から連言を取り出します。"
  Hint (hidden := true) "入力例：`have h : E R A ∧ ¬ E R R := (hR R).mp hRR`。変数名は画面に合わせてください。"
  have h : E R A ∧ ¬ E R R := (hR R).mp hRR
  Hint "第二成分が自己所属の否定です。"
  Hint (hidden := true) "入力例：`exact h.2`。変数名は画面に合わせてください。"
  exact h.2
  Hint "逆方向では自己所属しないと仮定します。"
  Hint (hidden := true) "入力例：`intro hnRR`。変数名は画面に合わせてください。"
  intro hnRR
  Hint (strict := true) "ここで追加仮定 hRA が必要になります。"
  Hint (hidden := true) "入力例：`have h : E R A ∧ ¬ E R R := ⟨hRA, hnRR⟩`。変数名は画面に合わせてください。"
  have h : E R A ∧ ¬ E R R := ⟨hRA, hnRR⟩
  Hint "限定された所属条件の逆方向で R の自己所属を得ます。"
  Hint (hidden := true) "入力例：`exact (hR R).mpr h`。変数名は画面に合わせてください。"
  exact (hR R).mpr h


Conclusion "追加仮定の下で自己所属と否定が同値になるを証明できました。\n\n### 証明の流れとLeanの対応\n1. 結論を構成する条件を個別に示す。 同値を二方向の含意に分けます。 Lean：`constructor`\n2. 仮定を置くか、任意の対象を固定する。 まず R が自身に属すると仮定します。 Lean：`intro hRR`\n3. 後で利用する中間結果を証明する。 所属条件から連言を取り出します。 Lean：`have h : E R A ∧ ¬ E R R := (hR R).mp hRR`\n4. 得られた証明を現在の結論に適用する。 第二成分が自己所属の否定です。 Lean：`exact h.2`\n5. 仮定を置くか、任意の対象を固定する。 逆方向では自己所属しないと仮定します。 Lean：`intro hnRR`\n6. 後で利用する中間結果を証明する。 ここで追加仮定 hRA が必要になります。 Lean：`have h : E R A ∧ ¬ E R R := ⟨hRA, hnRR⟩`\n7. 得られた証明を現在の結論に適用する。 限定された所属条件の逆方向で R の自己所属を得ます。 Lean：`exact (hR R).mpr h`"
