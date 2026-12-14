import Game.Topics.CardinalityBijections

open Set

World "CardinalityBijections"
Level 39
Title "濃度の比較：反対称性に対応する性質"

Introduction "二方向の単射から得られるのは集合の等号ではなく、濃度の一致です。"

/-- 濃度の比較：反対称性に対応する性質。 -/
Statement {α β : Type*} (hab : TextII.SizeLE α β) (hba : TextII.SizeLE β α) : TextII.SameSize α β := by
  Hint "α から β への単射を取り出します。"
  rcases hab with ⟨f⟩
  Hint "β から α への単射を取り出します。"
  rcases hba with ⟨g⟩
  Hint "定理18.3から全単射を得ます。"
  rcases TextII.schroederBernstein f g f.injective g.injective with ⟨h, hh⟩
  Hint "濃度の一致を示す全単射を作ります。"
  exact ⟨Equiv.ofBijective h hh⟩

NewTheorem TextII.sizeLETrans

Conclusion "ここで証明した内容を次の問題でも利用します。"
