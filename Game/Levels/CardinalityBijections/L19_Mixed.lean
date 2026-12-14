import Game.Topics.CardinalityBijections

open Set

World "CardinalityBijections"
Level 19
Title "単射性の核心：中側と外側の衝突はない"

Introduction "A* が合成写像について閉じているからこそ、異なる分岐の出力が一致することはありません。"

/-- 単射性の核心：中側と外側の衝突はない。 -/
Statement {α β : Type*} (f : α → β) (g : β → α) (a b : α) (ha : a ∈ TextII.sbStar f g) (hb : b ∉ TextII.sbStar f g) : TextII.sbMap f g a ≠ TextII.sbMap f g b := by
  Hint "出力が等しいと仮定します。"
  intro heq
  Hint "中側の出力を f a に書き換えます。"
  rw [TextII.sbInside f g a ha] at heq
  Hint "両辺に g を適用して外側の計算規則をつなげます。"
  have hab : g (f a) = b := (congrArg g heq).trans (TextII.sbOutside f g b hb)
  Hint "閉性により g (f a) は A* に属します。"
  have hm := TextII.sbStarClosed f g a ha
  Hint "g (f a) を b に置き換えます。"
  rw [hab] at hm
  Hint "b が外側である仮定と矛盾します。"
  exact hb hm

NewTheorem TextII.sbBothOutside

Conclusion "ここで証明した内容を次の問題でも利用します。"
