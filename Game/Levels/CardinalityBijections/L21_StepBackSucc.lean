import Game.Topics.CardinalityBijections

open Set

World "CardinalityBijections"
Level 21
Title "全射性の準備：後続段階から一つ戻る"

Introduction "g(b) が後続段階に属するとき、g の単射性から f(a)=b となる元を取り出せます。"

/-- 全射性の準備：後続段階から一つ戻る。 -/
Statement {α β : Type*} (f : α → β) (g : β → α) (hg : Function.Injective g) (b : β) (n : ℕ) (hn : g b ∈ TextII.sbStage f g (n + 1)) : ∃ a : α, a ∈ TextII.sbStar f g ∧ f a = b := by
  Hint "後続段階を像の形に展開します。"
  change g b ∈ (g ∘ f) '' TextII.sbStage f g n at hn
  Hint "像の証人 a とその所属、等号を取り出します。"
  rcases hn with ⟨a, ha, heq⟩
  Hint "同じ a を証人として選びます。"
  refine ⟨a, ?_, ?_⟩
  Hint "段階 n に属するので A* に属します。"
  exact (TextII.sbStarMem f g a).mpr ⟨n, ha⟩
  Hint "f a = b は g の単射性で示せます。"
  apply hg
  Hint "像の等号は必要な等号と定義上同じです。"
  exact heq

NewTheorem TextII.sbInjective

Conclusion "ここで証明した内容を次の問題でも利用します。"
