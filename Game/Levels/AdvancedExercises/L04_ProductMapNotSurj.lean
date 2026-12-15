import Game.Topics.AdvancedExercises

open Set

World "AdvancedExercises"
Level 4
Title "演習29.1：直積を作る写像は一般には全射でない"

Introduction "全射でないことを示すには、一つ到達できない集合を見つければ十分です。"

/-- 演習29.1：直積を作る写像は一般には全射でない。 -/
Statement : ¬ Function.Surjective (TextII.productMap (α := Bool) (β := Bool)) := by
  Hint "全射性を仮定します。"
  intro hf
  Hint "対角集合の原像となる二つの集合を取り出します。"
  rcases hf TextII.diagonalTwo with ⟨⟨S,T⟩, h⟩
  Hint "直積写像の定義を展開します。"
  change S ×ˢ T = TextII.diagonalTwo at h
  Hint "対角二点の所属を取り出します。"
  rcases TextII.diagonalTwoMembers with ⟨h00,h11⟩
  Hint "直積側の所属に書き換えます。"
  rw [← h] at h00 h11
  Hint "成分を組み替える補助定理を使います。"
  have h01 := TextII.productCross S T false true false true h00 h11
  Hint "対角集合側に書き換えます。"
  rw [h] at h01
  Hint "交差点は対角集合に属さないので矛盾です。"
  exact TextII.diagonalTwoMissing h01

NewDefinition TextII.productMap
NewTheorem TextII.diagonalTwoMissing

Conclusion "この問題をクリアしました。証明の各段階で使った定義と定理を振り返りましょう。"
