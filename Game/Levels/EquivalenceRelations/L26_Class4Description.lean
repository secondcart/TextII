import Game.Topics.EquivalenceRelations

World "EquivalenceRelations"
Level 26
Title "演習11.8-A：法4の同値類の具体的な形"

Introduction "class4 r は法4の合同関係での r の同値類です。x-r=4*k と x=4*k+r の同値を示します。"

/-- 演習11.8-A：法4の同値類の具体的な形。表示された命題を証明してください。 -/
Statement (r : ℤ) : TextII.class4 r = {x : ℤ | ∃ k : ℤ, x = 4 * k + r} := by
  Hint "集合の外延性を使います。"
  Hint (hidden := true) "入力例：`apply Set.ext`。変数名は画面に合わせてください。"
  apply Set.ext
  Hint "任意の整数 x を取ります。"
  Hint (hidden := true) "入力例：`intro x`。変数名は画面に合わせてください。"
  intro x
  Hint "両方の集合への所属条件を存在命題へ展開します。"
  Hint (hidden := true) "入力例：`change (∃ k : ℤ, x - r = 4 * k) ↔ (∃ k : ℤ, x = 4 * k + r)`。変数名は画面に合わせてください。"
  change (∃ k : ℤ, x - r = 4 * k) ↔ (∃ k : ℤ, x = 4 * k + r)
  Hint "二方向に分けます。"
  Hint (hidden := true) "入力例：`constructor`。変数名は画面に合わせてください。"
  constructor
  Hint "左辺を仮定します。"
  Hint (hidden := true) "入力例：`intro h`。変数名は画面に合わせてください。"
  intro h
  Hint "整数 k と等式を取り出します。"
  Hint (hidden := true) "入力例：`rcases h with ⟨k, hk⟩`。変数名は画面に合わせてください。"
  rcases h with ⟨k, hk⟩
  Hint "同じ k を証人に選びます。"
  Hint (hidden := true) "入力例：`refine ⟨k, ?_⟩`。変数名は画面に合わせてください。"
  refine ⟨k, ?_⟩
  Hint "整数の等式を変形します。"
  Hint (hidden := true) "入力例：`omega`。変数名は画面に合わせてください。"
  omega
  Hint "逆方向を仮定します。"
  Hint (hidden := true) "入力例：`intro h`。変数名は画面に合わせてください。"
  intro h
  Hint "整数 k と等式を取り出します。"
  Hint (hidden := true) "入力例：`rcases h with ⟨k, hk⟩`。変数名は画面に合わせてください。"
  rcases h with ⟨k, hk⟩
  Hint "同じ k を証人に選びます。"
  Hint (hidden := true) "入力例：`refine ⟨k, ?_⟩`。変数名は画面に合わせてください。"
  refine ⟨k, ?_⟩
  Hint "x-r=4*k を導きます。"
  Hint (hidden := true) "入力例：`omega`。変数名は画面に合わせてください。"
  omega

NewDefinition TextII.class4

Conclusion "各同値類を整数の一次式で表せました。\n\n### 証明の流れとLeanの対応\n1. 結論を導く定理の前提を新たな目標とする。 集合の外延性を使います。 Lean：`apply Set.ext`\n2. 仮定を置くか、任意の対象を固定する。 任意の整数 x を取ります。 Lean：`intro x`\n3. 定義上等しい具体的な式に読み替える。 両方の集合への所属条件を存在命題へ展開します。 Lean：`change (∃ k : ℤ, x - r = 4 * k) ↔ (∃ k : ℤ, x = 4 * k + r)`\n4. 結論を構成する条件を個別に示す。 二方向に分けます。 Lean：`constructor`\n5. 仮定を置くか、任意の対象を固定する。 左辺を仮定します。 Lean：`intro h`\n6. 仮定を分解し、必要な証人や条件を取り出す。 整数 k と等式を取り出します。 Lean：`rcases h with ⟨k, hk⟩`\n7. 現在のゴールに対応する証明操作を行う。 同じ k を証人に選びます。 Lean：`refine ⟨k, ?_⟩`\n8. 整数・自然数の線形算術を確認する。 整数の等式を変形します。 Lean：`omega`\n9. 仮定を置くか、任意の対象を固定する。 逆方向を仮定します。 Lean：`intro h`\n10. 仮定を分解し、必要な証人や条件を取り出す。 整数 k と等式を取り出します。 Lean：`rcases h with ⟨k, hk⟩`\n11. 現在のゴールに対応する証明操作を行う。 同じ k を証人に選びます。 Lean：`refine ⟨k, ?_⟩`\n12. 整数・自然数の線形算術を確認する。 x-r=4*k を導きます。 Lean：`omega`"
