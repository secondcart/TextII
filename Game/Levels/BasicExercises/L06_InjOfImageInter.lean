import Game.Topics.BasicExercises

open Set

World "BasicExercises"
Level 6
Title "演習28.3-B：像の等式から単射性"

Introduction "全称命題にどの集合を代入すると元の等号が得られるでしょうか。ここが演習28.3の核心です。"

/-- 演習28.3-B：像の等式から単射性。 -/
Statement {α β : Type*} (f : α → β) (h : ∀ S T : Set α, f '' (S ∩ T) = f '' S ∩ f '' T) : Function.Injective f := by
  Hint "単射性の定義から始めます。"
  intro a b hab
  Hint "aだけの集合の像に属する証明を作ります。"
  have ha : f a ∈ f '' ({a} : Set α) := ⟨a, Set.mem_singleton_iff.mpr rfl, rfl⟩
  Hint "同じ値に写るためbだけの集合の像にも属します。"
  have hb : f a ∈ f '' ({b} : Set α) := ⟨b, Set.mem_singleton_iff.mpr rfl, hab.symm⟩
  Hint "二つの像の共通部分に属することを示します。"
  have hy : f a ∈ f '' ({a} : Set α) ∩ f '' ({b} : Set α) := ⟨ha, hb⟩
  Hint "全称命題を一元集合に適用し、逆向きに書き換えます。"
  rw [← h ({a} : Set α) ({b} : Set α)] at hy
  Hint "共通部分に属する原像を取り出します。"
  rcases hy with ⟨x, hx, _⟩
  Hint "一元集合への所属を等号に直します。"
  have hxa : x = a := Set.mem_singleton_iff.mp hx.1
  Hint "もう一方も等号に直します。"
  have hxb : x = b := Set.mem_singleton_iff.mp hx.2
  Hint "等号をつなぎます。"
  exact hxa.symm.trans hxb

NewTheorem TextII.reviewImageInterOfInj

Conclusion "この問題をクリアしました。どの仮定をどこで使ったか振り返りましょう。"
