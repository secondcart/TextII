import Game.Topics.BasicExercises

open Set

World "BasicExercises"
Level 5
Title "演習28.3-A：単射なら像の共通部分の等式が成立"

Introduction "第15ワールドの要素追跡を復習します。一方向の包含は単射性なしで成立します。"

/-- 演習28.3-A：単射なら像の共通部分の等式が成立。 -/
Statement {α β : Type*} (f : α → β) (hf : Function.Injective f) (S T : Set α) : f '' (S ∩ T) = f '' S ∩ f '' T := by
  Hint "相互包含を示します。"
  apply Set.Subset.antisymm
  Hint "常に成立する包含を使います。"
  exact TextII.imageInterSubset f S T
  Hint "逆方向の元を取ります。"
  intro y hy
  Hint "二つの像から原像を取り出します。"
  rcases hy with ⟨⟨s, hs, hsy⟩, ⟨t, ht, hty⟩⟩
  Hint "二つの原像が同じ値に写ることを示します。"
  have he : f s = f t := hsy.trans hty.symm
  Hint "単射性で元の等号に戻します。"
  have hst : s = t := hf he
  Hint "二つの証人を一つにまとめます。"
  subst t
  Hint "共通部分に属する原像を示します。"
  exact ⟨s, ⟨hs, ht⟩, hsy⟩

NewTheorem TextII.reviewRationalSquareLogical

Conclusion "この問題をクリアしました。どの仮定をどこで使ったか振り返りましょう。"
