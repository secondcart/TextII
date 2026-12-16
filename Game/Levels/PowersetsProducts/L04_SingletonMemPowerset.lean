import Game.Topics.PowersetsProducts

World "PowersetsProducts"
Level 4
Title "一点集合が冪集合に属する条件"

Introduction "a 一つからなる集合が A の部分集合であることと、a が A に属することは同値です。"

/-- 一点集合が冪集合に属する条件。表示された命題を証明してください。 -/
Statement {α : Type*} (A : Set α) (a : α) : ({a} : Set α) ∈ Set.powerset A ↔ a ∈ A := by
  Hint "定義上等しい具体的な式に読み替える。"
  Hint (hidden := true) "`change` で左辺を a の一点集合が A に含まれるという条件に変えます。集合は半角の波括弧で表します。"
  change ({a} : Set α) ⊆ A ↔ a ∈ A
  Hint "同値を二方向の含意に分けます。"
  Hint (hidden := true) "入力例：`constructor`。変数名は画面に合わせてください。"
  constructor
  Hint "一点集合が A の部分集合であると仮定します。"
  Hint (hidden := true) "入力例：`intro h`。変数名は画面に合わせてください。"
  intro h
  Hint "a がその一点集合に属することを示せば十分です。"
  Hint (hidden := true) "入力例：`apply h`。変数名は画面に合わせてください。"
  apply h
  Hint "一点集合への所属は a = a と同値です。"
  Hint (hidden := true) "入力例：`exact Set.mem_singleton_iff.mpr rfl`。変数名は画面に合わせてください。"
  exact Set.mem_singleton_iff.mpr rfl
  Hint "逆方向では a ∈ A が仮定です。"
  Hint (hidden := true) "入力例：`intro ha`。変数名は画面に合わせてください。"
  intro ha
  Hint "一点集合の任意の元 x を取ります。"
  Hint (hidden := true) "入力例：`intro x hx`。変数名は画面に合わせてください。"
  intro x hx
  Hint (strict := true) "後で利用する中間結果を証明する。"
  Hint (hidden := true) "`have` で一点集合への所属から x = a を取り出します。"
  have heq : x = a := Set.mem_singleton_iff.mp hx
  Hint "x を a に置き換えます。"
  Hint (hidden := true) "入力例：`subst x`。変数名は画面に合わせてください。"
  subst x
  Hint "目標 a ∈ A は仮定 ha です。"
  Hint (hidden := true) "入力例：`exact ha`。変数名は画面に合わせてください。"
  exact ha

Conclusion "冪集合の元と元の集合の元を混同しないことが大切です。\n\n### 証明の流れとLeanの対応\n1. 定義上等しい具体的な式に読み替える。 Lean：`change ({a} : Set α) ⊆ A ↔ a ∈ A`\n2. 結論を構成する条件を個別に示す。 同値を二方向の含意に分けます。 Lean：`constructor`\n3. 仮定を置くか、任意の対象を固定する。 一点集合が A の部分集合であると仮定します。 Lean：`intro h`\n4. 結論を導く定理の前提を新たな目標とする。 a がその一点集合に属することを示せば十分です。 Lean：`apply h`\n5. 得られた証明を現在の結論に適用する。 一点集合への所属は a = a と同値です。 Lean：`exact Set.mem_singleton_iff.mpr rfl`\n6. 仮定を置くか、任意の対象を固定する。 逆方向では a ∈ A が仮定です。 Lean：`intro ha`\n7. 仮定を置くか、任意の対象を固定する。 一点集合の任意の元 x を取ります。 Lean：`intro x hx`\n8. 後で利用する中間結果を証明する。 Lean：`have heq : x = a := Set.mem_singleton_iff.mp hx`\n9. 等しい対象を置き換える。 x を a に置き換えます。 Lean：`subst x`\n10. 得られた証明を現在の結論に適用する。 目標 a ∈ A は仮定 ha です。 Lean：`exact ha`"
