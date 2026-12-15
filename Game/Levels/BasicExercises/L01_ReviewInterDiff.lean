import Game.Topics.BasicExercises

open Set

World "BasicExercises"
Level 1
Title "演習28.1：集合演算と要素追跡"

Introduction "要素追跡で証明しましょう。集合の等号と連言の組み立て方を思い出してください。まず自分で最初の一手を考えてみましょう。"

/-- 演習28.1：集合演算と要素追跡。 -/
Statement {α : Type*} (A B C : Set α) : A ∩ (B \ C) = (A ∩ B) \ C := by
  Hint "集合の等号を元の所属条件に帰着します。"
  ext x
  Hint "二方向を考えます。"
  constructor
  Hint "左側の所属を仮定します。"
  intro hx
  Hint "三つの所属条件に分解します。"
  rcases hx with ⟨ha, hb, hc⟩
  Hint "連言の組み立て方を変えます。"
  exact ⟨⟨ha, hb⟩, hc⟩
  Hint "右側の所属を仮定します。"
  intro hx
  Hint "三つの条件を取り出します。"
  rcases hx with ⟨⟨ha, hb⟩, hc⟩
  Hint "左側の所属条件を組み立てます。"
  exact ⟨ha, hb, hc⟩


Conclusion "この問題をクリアしました。どの仮定をどこで使ったか振り返りましょう。"
