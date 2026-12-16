import Game.Topics.OrderRelations

World "OrderRelations"
Level 26
Title "一点集合二つの上限"

Introduction "上界のうち最小の集合は 1 と 2 だけを含む集合です。"

/-- 一点集合二つの上限。表示された命題を証明してください。 -/
Statement : TextII.SupIn (fun S T : Set ℕ => S ⊆ T) TextII.singletons12 ({1, 2} : Set ℕ) := by
  Hint "上界性と最小性に分けます。"
  Hint (hidden := true) "入力例：`constructor`。変数名は画面に合わせてください。"
  constructor
  Hint "上界の必要十分条件を使います。"
  Hint (hidden := true) "入力例：`apply (TextII.singletonUpperIff _).mpr`。変数名は画面に合わせてください。"
  apply (TextII.singletonUpperIff _).mpr
  Hint "1 と 2 の所属を示します。"
  Hint (hidden := true) "入力例：`constructor`。変数名は画面に合わせてください。"
  constructor
  Hint "1 は二元集合に属します。"
  Hint (hidden := true) "入力例：`simp`。変数名は画面に合わせてください。"
  simp
  Hint "2 も二元集合に属します。"
  Hint (hidden := true) "入力例：`simp`。変数名は画面に合わせてください。"
  simp
  Hint "任意の上界 U と二元集合の元 x を取ります。"
  Hint (hidden := true) "入力例：`intro U hU x hx`。変数名は画面に合わせてください。"
  intro U hU x hx
  Hint (strict := true) "U は 1 と 2 を含みます。"
  Hint (hidden := true) "入力例：`have h := (TextII.singletonUpperIff U).mp hU`。変数名は画面に合わせてください。"
  have h := (TextII.singletonUpperIff U).mp hU
  Hint "二元集合の所属は選言です。"
  Hint (hidden := true) "入力例：`change x = 1 ∨ x = 2 at hx`。変数名は画面に合わせてください。"
  change x = 1 ∨ x = 2 at hx
  Hint "x が 1 か 2 かに分けます。"
  Hint (hidden := true) "入力例：`rcases hx with heq | heq`。変数名は画面に合わせてください。"
  rcases hx with heq | heq
  Hint "x を 1 に置き換えます。"
  Hint (hidden := true) "入力例：`subst x`。変数名は画面に合わせてください。"
  subst x
  Hint "U の第一の所属を使います。"
  Hint (hidden := true) "入力例：`exact h.1`。変数名は画面に合わせてください。"
  exact h.1
  Hint "x を 2 に置き換えます。"
  Hint (hidden := true) "入力例：`subst x`。変数名は画面に合わせてください。"
  subst x
  Hint "U の第二の所属を使います。"
  Hint (hidden := true) "入力例：`exact h.2`。変数名は画面に合わせてください。"
  exact h.2

NewTheorem TextII.singletonUpperIff

Conclusion "この集合は元の二つの一点集合のどちらでもありません。\n\n### 証明の流れとLeanの対応\n1. 結論を構成する条件を個別に示す。 上界性と最小性に分けます。 Lean：`constructor`\n2. 結論を導く定理の前提を新たな目標とする。 上界の必要十分条件を使います。 Lean：`apply (TextII.singletonUpperIff _).mpr`\n3. 結論を構成する条件を個別に示す。 1 と 2 の所属を示します。 Lean：`constructor`\n4. 指定された規則で式を簡約する。 1 は二元集合に属します。 Lean：`simp`\n5. 指定された規則で式を簡約する。 2 も二元集合に属します。 Lean：`simp`\n6. 仮定を置くか、任意の対象を固定する。 任意の上界 U と二元集合の元 x を取ります。 Lean：`intro U hU x hx`\n7. 後で利用する中間結果を証明する。 U は 1 と 2 を含みます。 Lean：`have h := (TextII.singletonUpperIff U).mp hU`\n8. 定義上等しい具体的な式に読み替える。 二元集合の所属は選言です。 Lean：`change x = 1 ∨ x = 2 at hx`\n9. 仮定を分解し、必要な証人や条件を取り出す。 x が 1 か 2 かに分けます。 Lean：`rcases hx with heq | heq`\n10. 等しい対象を置き換える。 x を 1 に置き換えます。 Lean：`subst x`\n11. 得られた証明を現在の結論に適用する。 U の第一の所属を使います。 Lean：`exact h.1`\n12. 等しい対象を置き換える。 x を 2 に置き換えます。 Lean：`subst x`\n13. 得られた証明を現在の結論に適用する。 U の第二の所属を使います。 Lean：`exact h.2`"
