import Game.Topics.StructureIsomorphisms

open Set

World "StructureIsomorphisms"
Level 11
Title "二元の鎖の反対称性"

Introduction "二元の鎖の反対称性。定義と既習の定理を一つずつ使いましょう。"

/-- 二元の鎖の反対称性。 -/
Statement : TextII.RelAntisymm TextII.chainOrder := by
  Hint "両方向の関係を仮定します。"
  intro x y hxy hyx
  Hint "最初の関係を分けます。"
  rcases hxy with he | ⟨hx, hy⟩
  Hint "等号なら直ちに終わります。"
  exact he
  Hint "逆方向の関係を分けます。"
  rcases hyx with he | ⟨hyf, hxt⟩
  Hint "逆向きの等号を反転します。"
  exact he.symm
  Hint "xがfalseかつtrueになることに矛盾します。"
  have hbad : false = true := hx.symm.trans hxt
  Hint "異なる真理値の等号は不可能です。"
  cases hbad

NewTheorem TextII.chainOrderRefl

Conclusion "この問題をクリアしました。次の問題へ進みましょう。"
