import Game.Topics.PowersetsProducts

World "PowersetsProducts"
Level 29
Title "演習9.7(3)：空集合との直積"

Introduction "任意の集合 A と空集合との直積は空集合です。第二成分を選べないためです。外延性を一段だけ適用し、連言と False の問題に変換します。"

/-- 演習9.7(3)：空集合との直積。表示された命題を証明してください。 -/
Statement {α β : Type*} (A : Set α) : Set.prod A (∅ : Set β) = (∅ : Set (α × β)) := by
  Hint "集合の外延性を一段適用します。"
  Hint (hidden := true) "入力例：`apply Set.ext`。変数名は画面に合わせてください。"
  apply Set.ext
  Hint "任意の順序対 p を取ります。"
  Hint (hidden := true) "入力例：`intro p`。変数名は画面に合わせてください。"
  intro p
  Hint "直積と空集合への所属を定義に従って連言と False に展開します。"
  Hint (hidden := true) "入力例：`change (p.1 ∈ A ∧ False) ↔ False`。変数名は画面に合わせてください。"
  change (p.1 ∈ A ∧ False) ↔ False
  Hint "同値を二方向に分けます。"
  Hint (hidden := true) "入力例：`constructor`。変数名は画面に合わせてください。"
  constructor
  Hint "直積への所属条件を仮定します。"
  Hint (hidden := true) "入力例：`intro h`。変数名は画面に合わせてください。"
  intro h
  Hint "第二成分の条件は False なので矛盾です。"
  Hint (hidden := true) "入力例：`exact h.2`。変数名は画面に合わせてください。"
  exact h.2
  Hint "逆方向では False を仮定します。"
  Hint (hidden := true) "入力例：`intro hf`。変数名は画面に合わせてください。"
  intro hf
  Hint "矛盾から任意の命題が従います。"
  Hint (hidden := true) "入力例：`exact False.elim hf`。変数名は画面に合わせてください。"
  exact False.elim hf

Conclusion "空集合の冪集合は一点集合ですが、空集合との直積は空集合です。集合の元の型と所属条件を意識しましょう。\n\n### 証明の流れとLeanの対応\n1. 結論を導く定理の前提を新たな目標とする。 集合の外延性を一段適用します。 Lean：`apply Set.ext`\n2. 仮定を置くか、任意の対象を固定する。 任意の順序対 p を取ります。 Lean：`intro p`\n3. 定義上等しい具体的な式に読み替える。 直積と空集合への所属を定義に従って連言と False に展開します。 Lean：`change (p.1 ∈ A ∧ False) ↔ False`\n4. 結論を構成する条件を個別に示す。 同値を二方向に分けます。 Lean：`constructor`\n5. 仮定を置くか、任意の対象を固定する。 直積への所属条件を仮定します。 Lean：`intro h`\n6. 得られた証明を現在の結論に適用する。 第二成分の条件は False なので矛盾です。 Lean：`exact h.2`\n7. 仮定を置くか、任意の対象を固定する。 逆方向では False を仮定します。 Lean：`intro hf`\n8. 得られた証明を現在の結論に適用する。 矛盾から任意の命題が従います。 Lean：`exact False.elim hf`"
