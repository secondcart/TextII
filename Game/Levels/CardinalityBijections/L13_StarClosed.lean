import Game.Topics.CardinalityBijections

open Set

World "CardinalityBijections"
Level 13
Title "A* は合成写像について閉じている"

Introduction "所属する段階 n を取り出し、次の段階 n+1 に移ることを証明します。"

/-- A* は合成写像について閉じている。 -/
Statement {α β : Type*} (f : α → β) (g : β → α) (a : α) (ha : a ∈ TextII.sbStar f g) : g (f a) ∈ TextII.sbStar f g := by
  Hint "所属する段階 n を取り出します。"
  rcases (TextII.sbStarMem f g a).mp ha with ⟨n, hn⟩
  Hint "和集合への所属を存在命題に変換します。"
  apply (TextII.sbStarMem f g (g (f a))).mpr
  Hint "次の段階を選びます。"
  refine ⟨n + 1, ?_⟩
  Hint "次の段階の定義を展開します。"
  change g (f a) ∈ (g ∘ f) '' TextII.sbStage f g n
  Hint "像の証人は元の入力 a です。"
  exact ⟨a, hn, rfl⟩

NewTheorem TextII.sbStarMem

Conclusion "ここで証明した内容を次の問題でも利用します。"
