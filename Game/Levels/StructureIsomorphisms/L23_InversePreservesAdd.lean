import Game.Topics.StructureIsomorphisms

open Set

World "StructureIsomorphisms"
Level 23
Title "演習27.2(3)：加法を保つ全単射の逆も加法を保つ"

Introduction "二項演算の存在だけを仮定し、群や環の法則は使いません。"

/-- 演習27.2(3)：加法を保つ全単射の逆も加法を保つ。 -/
Statement {α β : Type*} [Add α] [Add β] (e : α ≃ β) (h : TextII.PreservesAdd e) : TextII.PreservesAdd e.symm := by
  Hint "終域の二元を取ります。"
  intro u v
  Hint "単射を両辺に適用した等号を証明すれば十分です。"
  apply e.injective
  Hint "右辺の加法を保存する仮定で書き換えます。"
  rw [h (e.symm u) (e.symm v)]
  Hint "逆写像との合成を三箇所で書き換えます。"
  rw [e.apply_symm_apply (u + v), e.apply_symm_apply u, e.apply_symm_apply v]

NewTheorem TextII.evenDoubleAdd

Conclusion "この問題をクリアしました。次の問題へ進みましょう。"
