import Game.Topics.EquivalenceRelations

World "EquivalenceRelations"
Level 23
Title "定理11.6：分割を一往復して復元する"

Introduction "分割から関係を作り、同値類を集めると元の分割に戻ることを示します。今回はブロックの非空性も使用します。"

/-- 定理11.6：分割を一往復して復元する。表示された命題を証明してください。 -/
Statement {α : Type*} {P : Set (Set α)} (hP : TextII.IsPartition P) : TextII.classes (TextII.sameBlock P) = P := by
  Hint "集合の集合の等号なので外延性を一段だけ適用します。"
  apply Set.ext
  Hint "任意の集合 S を取ります。"
  intro S
  Hint "二方向に分けます。"
  constructor
  Hint "S が新しい同値類全体に属すると仮定します。"
  intro hS
  Hint "S を指定する代表元 a を取り出します。"
  rcases hS with ⟨a, heq⟩
  Hint "S を a の同値類に置き換えます。"
  subst S
  Hint "a を含む元のブロック T を取ります。"
  rcases hP.2.2 a with ⟨T, hT, ha⟩
  Hint "a の同値類を T に書き換えます。"
  rw [TextII.blockClassEq hP T hT a ha]
  Hint "T は元の分割に属します。"
  exact hT
  Hint "逆向きでは S が元の分割に属すると仮定します。"
  intro hS
  Hint "非空性から S の元 a を取ります。"
  rcases hP.1 S hS with ⟨a, ha⟩
  Hint "a を代表元として S を同値類で表します。"
  refine ⟨a, ?_⟩
  Hint "右辺の同値類を S に書き換えて等号を閉じます。"
  rw [TextII.blockClassEq hP S hS a ha]

NewTheorem TextII.blockClassEq

Conclusion "同値関係と分割の構成が互いに逆であることを確認しました。"
