import Game.Topics.FiniteInfinite

World "FiniteInfinite"
Level 22
Title "真部分集合の包含写像は全射でない"

Introduction "S ≠ Set.univ は S が型全体の真部分集合であることを表します。"

/-- 真部分集合の包含写像は全射でない。 -/
Statement {α : Type*} (S : Set α) (hS : S ≠ Set.univ) : ¬ Function.Surjective (TextII.inclusion S) := by
  Hint "全射性を仮定します。"
  Hint (hidden := true) "入力例：`intro hs`。変数名は画面に合わせてください。"
  intro hs
  Hint "S が全体集合だと示せば矛盾します。"
  Hint (hidden := true) "入力例：`apply hS`。変数名は画面に合わせてください。"
  apply hS
  Hint "集合の外延性を使います。"
  Hint (hidden := true) "入力例：`apply Set.ext`。変数名は画面に合わせてください。"
  apply Set.ext
  Hint "任意の x を取ります。"
  Hint (hidden := true) "入力例：`intro x`。変数名は画面に合わせてください。"
  intro x
  Hint "所属条件の同値を二方向に分けます。"
  Hint (hidden := true) "入力例：`constructor`。変数名は画面に合わせてください。"
  constructor
  Hint "左辺への所属を仮定します。"
  Hint (hidden := true) "入力例：`intro hx`。変数名は画面に合わせてください。"
  intro hx
  Hint "全体集合への所属は常に真です。"
  Hint (hidden := true) "入力例：`change True`。変数名は画面に合わせてください。"
  change True
  Hint "真の命題を証明します。"
  Hint (hidden := true) "入力例：`exact True.intro`。変数名は画面に合わせてください。"
  exact True.intro
  Hint "逆方向の仮定を取ります。"
  Hint (hidden := true) "入力例：`intro hx`。変数名は画面に合わせてください。"
  intro hx
  Hint "全射性から x に対応する S の元を得ます。"
  Hint (hidden := true) "入力例：`rcases hs x with ⟨y, hy⟩`。変数名は画面に合わせてください。"
  rcases hs x with ⟨y, hy⟩
  Hint "包含写像の定義を展開します。"
  Hint (hidden := true) "入力例：`change y.val = x at hy`。変数名は画面に合わせてください。"
  change y.val = x at hy
  Hint "x を y.val に書き換えます。"
  Hint (hidden := true) "入力例：`rw [← hy]`。変数名は画面に合わせてください。"
  rw [← hy]
  Hint "y が S に属することを利用します。"
  Hint (hidden := true) "入力例：`exact y.property`。変数名は画面に合わせてください。"
  exact y.property

NewTheorem TextII.subsetCardLe

Conclusion "真部分集合では到達しない元が存在します。\n\n### 証明の流れとLeanの対応\n1. 仮定を置くか、任意の対象を固定する。 全射性を仮定します。 Lean：`intro hs`\n2. 結論を導く定理の前提を新たな目標とする。 S が全体集合だと示せば矛盾します。 Lean：`apply hS`\n3. 結論を導く定理の前提を新たな目標とする。 集合の外延性を使います。 Lean：`apply Set.ext`\n4. 仮定を置くか、任意の対象を固定する。 任意の x を取ります。 Lean：`intro x`\n5. 結論を構成する条件を個別に示す。 所属条件の同値を二方向に分けます。 Lean：`constructor`\n6. 仮定を置くか、任意の対象を固定する。 左辺への所属を仮定します。 Lean：`intro hx`\n7. 定義上等しい具体的な式に読み替える。 全体集合への所属は常に真です。 Lean：`change True`\n8. 得られた証明を現在の結論に適用する。 真の命題を証明します。 Lean：`exact True.intro`\n9. 仮定を置くか、任意の対象を固定する。 逆方向の仮定を取ります。 Lean：`intro hx`\n10. 仮定を分解し、必要な証人や条件を取り出す。 全射性から x に対応する S の元を得ます。 Lean：`rcases hs x with ⟨y, hy⟩`\n11. 定義上等しい具体的な式に読み替える。 包含写像の定義を展開します。 Lean：`change y.val = x at hy`\n12. 等式または同値を用いて書き換える。 x を y.val に書き換えます。 Lean：`rw [← hy]`\n13. 得られた証明を現在の結論に適用する。 y が S に属することを利用します。 Lean：`exact y.property`"
