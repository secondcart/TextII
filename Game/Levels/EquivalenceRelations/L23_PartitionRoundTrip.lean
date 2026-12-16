import Game.Topics.EquivalenceRelations

World "EquivalenceRelations"
Level 23
Title "定理11.6：分割を一往復して復元する"

Introduction "分割から関係を作り、同値類を集めると元の分割に戻ることを示します。今回はブロックの非空性も使用します。"

/-- 定理11.6：分割を一往復して復元する。表示された命題を証明してください。 -/
Statement {α : Type*} {P : Set (Set α)} (hP : TextII.IsPartition P) : TextII.classes (TextII.sameBlock P) = P := by
  Hint "集合の集合の等号なので外延性を一段だけ適用します。"
  Hint (hidden := true) "入力例：`apply Set.ext`。変数名は画面に合わせてください。"
  apply Set.ext
  Hint "任意の集合 S を取ります。"
  Hint (hidden := true) "入力例：`intro S`。変数名は画面に合わせてください。"
  intro S
  Hint "二方向に分けます。"
  Hint (hidden := true) "入力例：`constructor`。変数名は画面に合わせてください。"
  constructor
  Hint "S が新しい同値類全体に属すると仮定します。"
  Hint (hidden := true) "入力例：`intro hS`。変数名は画面に合わせてください。"
  intro hS
  Hint "S を指定する代表元 a を取り出します。"
  Hint (hidden := true) "入力例：`rcases hS with ⟨a, heq⟩`。変数名は画面に合わせてください。"
  rcases hS with ⟨a, heq⟩
  Hint "S を a の同値類に置き換えます。"
  Hint (hidden := true) "入力例：`subst S`。変数名は画面に合わせてください。"
  subst S
  Hint "a を含む元のブロック T を取ります。"
  Hint (hidden := true) "入力例：`rcases hP.2.2 a with ⟨T, hT, ha⟩`。変数名は画面に合わせてください。"
  rcases hP.2.2 a with ⟨T, hT, ha⟩
  Hint "a の同値類を T に書き換えます。"
  Hint (hidden := true) "入力例：`rw [TextII.blockClassEq hP T hT a ha]`。変数名は画面に合わせてください。"
  rw [TextII.blockClassEq hP T hT a ha]
  Hint "T は元の分割に属します。"
  Hint (hidden := true) "入力例：`exact hT`。変数名は画面に合わせてください。"
  exact hT
  Hint "逆向きでは S が元の分割に属すると仮定します。"
  Hint (hidden := true) "入力例：`intro hS`。変数名は画面に合わせてください。"
  intro hS
  Hint "非空性から S の元 a を取ります。"
  Hint (hidden := true) "入力例：`rcases hP.1 S hS with ⟨a, ha⟩`。変数名は画面に合わせてください。"
  rcases hP.1 S hS with ⟨a, ha⟩
  Hint "a を代表元として S を同値類で表します。"
  Hint (hidden := true) "入力例：`refine ⟨a, ?_⟩`。変数名は画面に合わせてください。"
  refine ⟨a, ?_⟩
  Hint "右辺の同値類を S に書き換えて等号を閉じます。"
  Hint (hidden := true) "入力例：`rw [TextII.blockClassEq hP S hS a ha]`。変数名は画面に合わせてください。"
  rw [TextII.blockClassEq hP S hS a ha]

NewTheorem TextII.blockClassEq

Conclusion "同値関係と分割の構成が互いに逆であることを確認しました。\n\n### 証明の流れとLeanの対応\n1. 結論を導く定理の前提を新たな目標とする。 集合の集合の等号なので外延性を一段だけ適用します。 Lean：`apply Set.ext`\n2. 仮定を置くか、任意の対象を固定する。 任意の集合 S を取ります。 Lean：`intro S`\n3. 結論を構成する条件を個別に示す。 二方向に分けます。 Lean：`constructor`\n4. 仮定を置くか、任意の対象を固定する。 S が新しい同値類全体に属すると仮定します。 Lean：`intro hS`\n5. 仮定を分解し、必要な証人や条件を取り出す。 S を指定する代表元 a を取り出します。 Lean：`rcases hS with ⟨a, heq⟩`\n6. 等しい対象を置き換える。 S を a の同値類に置き換えます。 Lean：`subst S`\n7. 仮定を分解し、必要な証人や条件を取り出す。 a を含む元のブロック T を取ります。 Lean：`rcases hP.2.2 a with ⟨T, hT, ha⟩`\n8. 等式または同値を用いて書き換える。 a の同値類を T に書き換えます。 Lean：`rw [TextII.blockClassEq hP T hT a ha]`\n9. 得られた証明を現在の結論に適用する。 T は元の分割に属します。 Lean：`exact hT`\n10. 仮定を置くか、任意の対象を固定する。 逆向きでは S が元の分割に属すると仮定します。 Lean：`intro hS`\n11. 仮定を分解し、必要な証人や条件を取り出す。 非空性から S の元 a を取ります。 Lean：`rcases hP.1 S hS with ⟨a, ha⟩`\n12. 現在のゴールに対応する証明操作を行う。 a を代表元として S を同値類で表します。 Lean：`refine ⟨a, ?_⟩`\n13. 等式または同値を用いて書き換える。 右辺の同値類を S に書き換えて等号を閉じます。 Lean：`rw [TextII.blockClassEq hP S hS a ha]`"
