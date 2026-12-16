import Game.Topics.Sets

World "Sets"
Level 8
Title "一点集合の包含と subst"

Introduction "
一点集合の元は、その唯一の要素に等しいです。`subst` は等号を利用して変数を置換し、関連する仮定も整理します。
"

/-- 一点集合の包含と subst。表示された命題を証明してください。 -/
Statement : ({1} : Set ℤ) ⊆ {1, 2} := by
  Hint "仮定を置くか、任意の対象を固定する。"
  Hint (hidden := true) "`intro x hx` で左側の集合の任意の元を取ります。"
  intro x hx
  Hint (strict := true) "後で利用する中間結果を証明する。"
  Hint (hidden := true) "`have heq : {x} = 1 := Set.mem_singleton_iff.mp {hx}` で等号を得ます。"
  have heq : x = 1 := Set.mem_singleton_iff.mp hx
  Hint "等しい対象を置き換える。"
  Hint (hidden := true) "`subst {x}` で x を 1 に置き換えます。"
  subst x
  Hint "1 が右の集合に属することは  で確認できます。"
  Hint (hidden := true) "1 が右の集合に属することは `simp` で確認できます。"
  simp

NewTactic subst

Conclusion "
一点集合への所属を等号に直してから置き換えると、具体的な所属の問題になります。
"
