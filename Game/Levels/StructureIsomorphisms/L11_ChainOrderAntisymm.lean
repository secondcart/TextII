import Game.Topics.StructureIsomorphisms

open Set

World "StructureIsomorphisms"
Level 11
Title "二元の鎖の反対称性"

Introduction "二元の鎖の反対称性。定義と既習の定理を一つずつ使いましょう。"

/-- 二元の鎖の反対称性。 -/
Statement : TextII.RelAntisymm TextII.chainOrder := by
  Hint "両方向の関係を仮定します。"
  Hint (hidden := true) "入力例：`intro x y hxy hyx`。変数名は画面に合わせてください。"
  intro x y hxy hyx
  Hint "最初の関係を分けます。"
  Hint (hidden := true) "入力例：`rcases hxy with he | ⟨hx, hy⟩`。変数名は画面に合わせてください。"
  rcases hxy with he | ⟨hx, hy⟩
  Hint "等号なら直ちに終わります。"
  Hint (hidden := true) "入力例：`exact he`。変数名は画面に合わせてください。"
  exact he
  Hint "逆方向の関係を分けます。"
  Hint (hidden := true) "入力例：`rcases hyx with he | ⟨hyf, hxt⟩`。変数名は画面に合わせてください。"
  rcases hyx with he | ⟨hyf, hxt⟩
  Hint "逆向きの等号を反転します。"
  Hint (hidden := true) "入力例：`exact he.symm`。変数名は画面に合わせてください。"
  exact he.symm
  Hint (strict := true) "xがfalseかつtrueになることに矛盾します。"
  Hint (hidden := true) "入力例：`have hbad : false = true := hx.symm.trans hxt`。変数名は画面に合わせてください。"
  have hbad : false = true := hx.symm.trans hxt
  Hint "異なる真理値の等号は不可能です。"
  Hint (hidden := true) "入力例：`cases hbad`。変数名は画面に合わせてください。"
  cases hbad

NewTheorem TextII.chainOrderRefl

Conclusion "この問題をクリアしました。次の問題へ進みましょう。\n\n### 証明の流れとLeanの対応\n1. 仮定を置くか、任意の対象を固定する。 両方向の関係を仮定します。 Lean：`intro x y hxy hyx`\n2. 仮定を分解し、必要な証人や条件を取り出す。 最初の関係を分けます。 Lean：`rcases hxy with he | ⟨hx, hy⟩`\n3. 得られた証明を現在の結論に適用する。 等号なら直ちに終わります。 Lean：`exact he`\n4. 仮定を分解し、必要な証人や条件を取り出す。 逆方向の関係を分けます。 Lean：`rcases hyx with he | ⟨hyf, hxt⟩`\n5. 得られた証明を現在の結論に適用する。 逆向きの等号を反転します。 Lean：`exact he.symm`\n6. 後で利用する中間結果を証明する。 xがfalseかつtrueになることに矛盾します。 Lean：`have hbad : false = true := hx.symm.trans hxt`\n7. 現在のゴールに対応する証明操作を行う。 異なる真理値の等号は不可能です。 Lean：`cases hbad`"
