import Game.Topics.StructureIsomorphisms

open Set

World "StructureIsomorphisms"
Level 12
Title "二元の鎖の推移性"

Introduction "二元の鎖の推移性。定義と既習の定理を一つずつ使いましょう。"

/-- 二元の鎖の推移性。 -/
Statement : TextII.RelTrans TextII.chainOrder := by
  Hint "三つの元と二つの関係を仮定します。"
  Hint (hidden := true) "入力例：`intro x y z hxy hyz`。変数名は画面に合わせてください。"
  intro x y z hxy hyz
  Hint "最初の関係を場合分けします。"
  Hint (hidden := true) "入力例：`rcases hxy with he | ⟨hx, hy⟩`。変数名は画面に合わせてください。"
  rcases hxy with he | ⟨hx, hy⟩
  Hint "等しい元を置き換えます。"
  Hint (hidden := true) "入力例：`subst x`。変数名は画面に合わせてください。"
  subst x
  Hint "残った関係は仮定です。"
  Hint (hidden := true) "入力例：`exact hyz`。変数名は画面に合わせてください。"
  exact hyz
  Hint "第二の関係も場合分けします。"
  Hint (hidden := true) "入力例：`rcases hyz with he | ⟨hyf, hz⟩`。変数名は画面に合わせてください。"
  rcases hyz with he | ⟨hyf, hz⟩
  Hint "最後の元を置き換えます。"
  Hint (hidden := true) "入力例：`subst z`。変数名は画面に合わせてください。"
  subst z
  Hint "falseからtrueへの関係です。"
  Hint (hidden := true) "入力例：`exact Or.inr ⟨hx, hy⟩`。変数名は画面に合わせてください。"
  exact Or.inr ⟨hx, hy⟩
  Hint (strict := true) "中間の元がtrueとfalseの両方になる矛盾です。"
  Hint (hidden := true) "入力例：`have hbad : true = false := hy.symm.trans hyf`。変数名は画面に合わせてください。"
  have hbad : true = false := hy.symm.trans hyf
  Hint "異なる真理値の等号は不可能です。"
  Hint (hidden := true) "入力例：`cases hbad`。変数名は画面に合わせてください。"
  cases hbad

NewTheorem TextII.chainOrderAntisymm

Conclusion "この問題をクリアしました。次の問題へ進みましょう。\n\n### 証明の流れとLeanの対応\n1. 仮定を置くか、任意の対象を固定する。 三つの元と二つの関係を仮定します。 Lean：`intro x y z hxy hyz`\n2. 仮定を分解し、必要な証人や条件を取り出す。 最初の関係を場合分けします。 Lean：`rcases hxy with he | ⟨hx, hy⟩`\n3. 等しい対象を置き換える。 等しい元を置き換えます。 Lean：`subst x`\n4. 得られた証明を現在の結論に適用する。 残った関係は仮定です。 Lean：`exact hyz`\n5. 仮定を分解し、必要な証人や条件を取り出す。 第二の関係も場合分けします。 Lean：`rcases hyz with he | ⟨hyf, hz⟩`\n6. 等しい対象を置き換える。 最後の元を置き換えます。 Lean：`subst z`\n7. 得られた証明を現在の結論に適用する。 falseからtrueへの関係です。 Lean：`exact Or.inr ⟨hx, hy⟩`\n8. 後で利用する中間結果を証明する。 中間の元がtrueとfalseの両方になる矛盾です。 Lean：`have hbad : true = false := hy.symm.trans hyf`\n9. 現在のゴールに対応する証明操作を行う。 異なる真理値の等号は不可能です。 Lean：`cases hbad`"
