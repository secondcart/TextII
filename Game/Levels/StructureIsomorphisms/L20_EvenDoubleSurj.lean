import Game.Topics.StructureIsomorphisms

open Set

World "StructureIsomorphisms"
Level 20
Title "整数から偶数全体への全射性"

Introduction "整数から偶数全体への全射性。定義と既習の定理を一つずつ使いましょう。"

/-- 整数から偶数全体への全射性。 -/
Statement : Function.Surjective TextII.evenDouble := by
  Hint "任意の偶数を取ります。"
  Hint (hidden := true) "入力例：`intro z`。変数名は画面に合わせてください。"
  intro z
  Hint "偶数であることの証人を取り出します。"
  Hint (hidden := true) "入力例：`rcases z.property with ⟨n, hn⟩`。変数名は画面に合わせてください。"
  rcases z.property with ⟨n, hn⟩
  Hint "その整数を原像として選びます。"
  Hint (hidden := true) "入力例：`refine ⟨n, ?_⟩`。変数名は画面に合わせてください。"
  refine ⟨n, ?_⟩
  Hint "部分型の等号を値の等号に帰着させます。"
  Hint (hidden := true) "入力例：`apply Subtype.ext`。変数名は画面に合わせてください。"
  apply Subtype.ext
  Hint "写像の定義を展開します。"
  Hint (hidden := true) "入力例：`change 2 * n = z.val`。変数名は画面に合わせてください。"
  change 2 * n = z.val
  Hint "証人の性質の等号を反転します。"
  Hint (hidden := true) "入力例：`exact hn.symm`。変数名は画面に合わせてください。"
  exact hn.symm

NewTheorem TextII.evenDoubleInj

Conclusion "この問題をクリアしました。次の問題へ進みましょう。\n\n### 証明の流れとLeanの対応\n1. 仮定を置くか、任意の対象を固定する。 任意の偶数を取ります。 Lean：`intro z`\n2. 仮定を分解し、必要な証人や条件を取り出す。 偶数であることの証人を取り出します。 Lean：`rcases z.property with ⟨n, hn⟩`\n3. 現在のゴールに対応する証明操作を行う。 その整数を原像として選びます。 Lean：`refine ⟨n, ?_⟩`\n4. 結論を導く定理の前提を新たな目標とする。 部分型の等号を値の等号に帰着させます。 Lean：`apply Subtype.ext`\n5. 定義上等しい具体的な式に読み替える。 写像の定義を展開します。 Lean：`change 2 * n = z.val`\n6. 得られた証明を現在の結論に適用する。 証人の性質の等号を反転します。 Lean：`exact hn.symm`"
