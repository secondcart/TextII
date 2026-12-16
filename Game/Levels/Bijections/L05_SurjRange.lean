import Game.Topics.Bijections

World "Bijections"
Level 5
Title "全射と像が終域に一致すること"

Introduction "第13ワールドの像 Set.range を用いて全射の定義を別の形で表現します。"

/-- 全射と像が終域に一致すること。 -/
Statement {α β : Type*} (f : α → β) : Function.Surjective f ↔ Set.range f = Set.univ := by
  Hint "同値の二方向を分けます。"
  Hint (hidden := true) "入力例：`constructor`。変数名は画面に合わせてください。"
  constructor
  Hint "全射性を仮定します。"
  Hint (hidden := true) "入力例：`intro hf`。変数名は画面に合わせてください。"
  intro hf
  Hint "集合の等号を所属条件の同値に帰着します。"
  Hint (hidden := true) "入力例：`apply Set.ext`。変数名は画面に合わせてください。"
  apply Set.ext
  Hint "終域の任意の元 y を取ります。"
  Hint (hidden := true) "入力例：`intro y`。変数名は画面に合わせてください。"
  intro y
  Hint "像の所属は存在命題、全体集合の所属は True です。"
  Hint (hidden := true) "入力例：`change (∃ x, f x = y) ↔ True`。変数名は画面に合わせてください。"
  change (∃ x, f x = y) ↔ True
  Hint "所属条件の同値を二方向に分けます。"
  Hint (hidden := true) "入力例：`constructor`。変数名は画面に合わせてください。"
  constructor
  Hint "像に属すると仮定します。"
  Hint (hidden := true) "入力例：`intro hy`。変数名は画面に合わせてください。"
  intro hy
  Hint "終域全体への所属は常に成立します。"
  Hint (hidden := true) "入力例：`exact True.intro`。変数名は画面に合わせてください。"
  exact True.intro
  Hint "終域全体への所属を仮定します。"
  Hint (hidden := true) "入力例：`intro hy`。変数名は画面に合わせてください。"
  intro hy
  Hint "全射性から入力の存在を得ます。"
  Hint (hidden := true) "入力例：`exact hf y`。変数名は画面に合わせてください。"
  exact hf y
  Hint "逆方向：像が全体集合に一致すると仮定します。"
  Hint (hidden := true) "入力例：`intro h`。変数名は画面に合わせてください。"
  intro h
  Hint "終域の任意の元 y を取ります。"
  Hint (hidden := true) "入力例：`intro y`。変数名は画面に合わせてください。"
  intro y
  Hint (strict := true) "y が終域全体に属することを用意します。"
  Hint (hidden := true) "入力例：`have hy : y ∈ (Set.univ : Set β) := True.intro`。変数名は画面に合わせてください。"
  have hy : y ∈ (Set.univ : Set β) := True.intro
  Hint "全体集合を像に書き換えます。"
  Hint (hidden := true) "入力例：`rw [← h] at hy`。変数名は画面に合わせてください。"
  rw [← h] at hy
  Hint "像への所属は、出力 y を与える入力の存在そのものです。"
  Hint (hidden := true) "入力例：`exact hy`。変数名は画面に合わせてください。"
  exact hy


Conclusion "全射性は終域と像が一致することと同値です。\n\n### 証明の流れとLeanの対応\n1. 結論を構成する条件を個別に示す。 同値の二方向を分けます。 Lean：`constructor`\n2. 仮定を置くか、任意の対象を固定する。 全射性を仮定します。 Lean：`intro hf`\n3. 結論を導く定理の前提を新たな目標とする。 集合の等号を所属条件の同値に帰着します。 Lean：`apply Set.ext`\n4. 仮定を置くか、任意の対象を固定する。 終域の任意の元 y を取ります。 Lean：`intro y`\n5. 定義上等しい具体的な式に読み替える。 像の所属は存在命題、全体集合の所属は True です。 Lean：`change (∃ x, f x = y) ↔ True`\n6. 結論を構成する条件を個別に示す。 所属条件の同値を二方向に分けます。 Lean：`constructor`\n7. 仮定を置くか、任意の対象を固定する。 像に属すると仮定します。 Lean：`intro hy`\n8. 得られた証明を現在の結論に適用する。 終域全体への所属は常に成立します。 Lean：`exact True.intro`\n9. 仮定を置くか、任意の対象を固定する。 終域全体への所属を仮定します。 Lean：`intro hy`\n10. 得られた証明を現在の結論に適用する。 全射性から入力の存在を得ます。 Lean：`exact hf y`\n11. 仮定を置くか、任意の対象を固定する。 逆方向：像が全体集合に一致すると仮定します。 Lean：`intro h`\n12. 仮定を置くか、任意の対象を固定する。 終域の任意の元 y を取ります。 Lean：`intro y`\n13. 後で利用する中間結果を証明する。 y が終域全体に属することを用意します。 Lean：`have hy : y ∈ (Set.univ : Set β) := True.intro`\n14. 等式または同値を用いて書き換える。 全体集合を像に書き換えます。 Lean：`rw [← h] at hy`\n15. 得られた証明を現在の結論に適用する。 像への所属は、出力 y を与える入力の存在そのものです。 Lean：`exact hy`"
