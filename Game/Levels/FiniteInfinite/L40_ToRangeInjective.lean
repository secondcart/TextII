import Game.Topics.FiniteInfinite

World "FiniteInfinite"
Level 40
Title "演習17.9準備：像へ制限しても単射"

Introduction "元の写像が単射なら、終域を像にしても単射性は維持されます。"

/-- 演習17.9準備：像へ制限しても単射。 -/
Statement {α β : Type*} (f : α → β) (hf : Function.Injective f) : Function.Injective (TextII.toRange f) := by
  Hint "入力と像での等号を導入します。"
  intro a b hab
  Hint "元の写像の単射性を適用します。"
  apply hf
  Hint "部分型の等号から値の等号を取り出します。"
  exact congrArg (fun y : Set.range f => y.val) hab

NewTheorem TextII.triplePairNoEquiv

Conclusion "像への写像の単射性が得られました。"
