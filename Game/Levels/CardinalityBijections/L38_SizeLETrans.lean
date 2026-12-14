import Game.Topics.CardinalityBijections

open Set

World "CardinalityBijections"
Level 38
Title "濃度の比較：推移性"

Introduction "二つの単射を合成することで、濃度の大小の推移性を示します。"

/-- 濃度の比較：推移性。 -/
Statement {α β γ : Type*} (hab : TextII.SizeLE α β) (hbc : TextII.SizeLE β γ) : TextII.SizeLE α γ := by
  Hint "α から β への単射を取り出します。"
  rcases hab with ⟨f⟩
  Hint "β から γ への単射を取り出します。"
  rcases hbc with ⟨g⟩
  Hint "合成写像を証人として選びます。"
  apply TextII.sizeLEOfInj (g ∘ f)
  Hint "第16回で証明した単射同士の合成を使います。"
  exact TextII.compInjective f g f.injective g.injective

NewTheorem TextII.sizeLERefl

Conclusion "ここで証明した内容を次の問題でも利用します。"
