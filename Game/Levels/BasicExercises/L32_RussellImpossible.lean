import Game.Topics.BasicExercises

open Set

World "BasicExercises"
Level 32
Title "演習28.9：Russellの逆理を二つの場合に分ける"

Introduction "抽象的な所属関係 E を使います。Cantorの定理では全射性を否定し、ここでは対象の存在を否定します。"

/-- 演習28.9：Russellの逆理を二つの場合に分ける。 -/
Statement {U : Type*} (E : U → U → Prop) : ¬ ∃ R : U, ∀ x : U, E x R ↔ ¬ E x x := by
  Hint "そのような対象が存在すると仮定します。"
  Hint (hidden := true) "入力例：`intro h`。変数名は画面に合わせてください。"
  intro h
  Hint "対象と所属条件を取り出します。"
  Hint (hidden := true) "入力例：`rcases h with ⟨R, hR⟩`。変数名は画面に合わせてください。"
  rcases h with ⟨R, hR⟩
  Hint (strict := true) "自身を代入します。"
  Hint (hidden := true) "入力例：`have hself : E R R ↔ ¬ E R R := hR R`。変数名は画面に合わせてください。"
  have hself : E R R ↔ ¬ E R R := hR R
  Hint (strict := true) "自己所属するかどうかで場合分けします。"
  Hint (hidden := true) "入力例：`by_cases hmem : E R R`。変数名は画面に合わせてください。"
  by_cases hmem : E R R
  Hint (strict := true) "順方向から非所属が得られます。"
  Hint (hidden := true) "入力例：`have hn : ¬ E R R := hself.mp hmem`。変数名は画面に合わせてください。"
  have hn : ¬ E R R := hself.mp hmem
  Hint "所属と非所属が矛盾します。"
  Hint (hidden := true) "入力例：`exact hn hmem`。変数名は画面に合わせてください。"
  exact hn hmem
  Hint (strict := true) "逆方向から所属が得られます。"
  Hint (hidden := true) "入力例：`have hp : E R R := hself.mpr hmem`。変数名は画面に合わせてください。"
  have hp : E R R := hself.mpr hmem
  Hint "非所属と矛盾します。"
  Hint (hidden := true) "入力例：`exact hmem hp`。変数名は画面に合わせてください。"
  exact hmem hp

NewTheorem TextII.noPowerBijection

Conclusion "この問題をクリアしました。どの仮定をどこで使ったか振り返りましょう。\n\n### 証明の流れとLeanの対応\n1. 仮定を置くか、任意の対象を固定する。 そのような対象が存在すると仮定します。 Lean：`intro h`\n2. 仮定を分解し、必要な証人や条件を取り出す。 対象と所属条件を取り出します。 Lean：`rcases h with ⟨R, hR⟩`\n3. 後で利用する中間結果を証明する。 自身を代入します。 Lean：`have hself : E R R ↔ ¬ E R R := hR R`\n4. 命題の真偽で場合分けする。 自己所属するかどうかで場合分けします。 Lean：`by_cases hmem : E R R`\n5. 後で利用する中間結果を証明する。 順方向から非所属が得られます。 Lean：`have hn : ¬ E R R := hself.mp hmem`\n6. 得られた証明を現在の結論に適用する。 所属と非所属が矛盾します。 Lean：`exact hn hmem`\n7. 後で利用する中間結果を証明する。 逆方向から所属が得られます。 Lean：`have hp : E R R := hself.mpr hmem`\n8. 得られた証明を現在の結論に適用する。 非所属と矛盾します。 Lean：`exact hmem hp`"
