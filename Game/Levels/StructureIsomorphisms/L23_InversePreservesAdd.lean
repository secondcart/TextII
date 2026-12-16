import Game.Topics.StructureIsomorphisms

open Set

World "StructureIsomorphisms"
Level 23
Title "演習27.2(3)：加法を保つ全単射の逆も加法を保つ"

Introduction "二項演算の存在だけを仮定し、群や環の法則は使いません。"

/-- 演習27.2(3)：加法を保つ全単射の逆も加法を保つ。 -/
Statement {α β : Type*} [Add α] [Add β] (e : α ≃ β) (h : TextII.PreservesAdd e) : TextII.PreservesAdd e.symm := by
  Hint "終域の二元を取ります。"
  Hint (hidden := true) "入力例：`intro u v`。変数名は画面に合わせてください。"
  intro u v
  Hint "単射を両辺に適用した等号を証明すれば十分です。"
  Hint (hidden := true) "入力例：`apply e.injective`。変数名は画面に合わせてください。"
  apply e.injective
  Hint "右辺の加法を保存する仮定で書き換えます。"
  Hint (hidden := true) "入力例：`rw [h (e.symm u) (e.symm v)]`。変数名は画面に合わせてください。"
  rw [h (e.symm u) (e.symm v)]
  Hint "逆写像との合成を三箇所で書き換えます。"
  Hint (hidden := true) "入力例：`rw [e.apply_symm_apply (u + v), e.apply_symm_apply u, e.apply_symm_apply v]`。変数名は画面に合わせてください。"
  rw [e.apply_symm_apply (u + v), e.apply_symm_apply u, e.apply_symm_apply v]

NewTheorem TextII.evenDoubleAdd

Conclusion "この問題をクリアしました。次の問題へ進みましょう。\n\n### 証明の流れとLeanの対応\n1. 仮定を置くか、任意の対象を固定する。 終域の二元を取ります。 Lean：`intro u v`\n2. 結論を導く定理の前提を新たな目標とする。 単射を両辺に適用した等号を証明すれば十分です。 Lean：`apply e.injective`\n3. 等式または同値を用いて書き換える。 右辺の加法を保存する仮定で書き換えます。 Lean：`rw [h (e.symm u) (e.symm v)]`\n4. 等式または同値を用いて書き換える。 逆写像との合成を三箇所で書き換えます。 Lean：`rw [e.apply_symm_apply (u + v), e.apply_symm_apply u, e.apply_symm_apply v]`"
