import Game.Topics.StructureIsomorphisms

open Set

World "StructureIsomorphisms"
Level 12
Title "二元の鎖の推移性"

Introduction "二元の鎖の推移性。定義と既習の定理を一つずつ使いましょう。"

/-- 二元の鎖の推移性。 -/
Statement : TextII.RelTrans TextII.chainOrder := by
  Hint "三つの元と二つの関係を仮定します。"
  intro x y z hxy hyz
  Hint "最初の関係を場合分けします。"
  rcases hxy with he | ⟨hx, hy⟩
  Hint "等しい元を置き換えます。"
  subst x
  Hint "残った関係は仮定です。"
  exact hyz
  Hint "第二の関係も場合分けします。"
  rcases hyz with he | ⟨hyf, hz⟩
  Hint "最後の元を置き換えます。"
  subst z
  Hint "falseからtrueへの関係です。"
  exact Or.inr ⟨hx, hy⟩
  Hint "中間の元がtrueとfalseの両方になる矛盾です。"
  have hbad : true = false := hy.symm.trans hyf
  Hint "異なる真理値の等号は不可能です。"
  cases hbad

NewTheorem TextII.chainOrderAntisymm

Conclusion "この問題をクリアしました。次の問題へ進みましょう。"
