import Game.Topics.NaiveSetTheory

open Set

World "NaiveSetTheory"
Level 3
Title "限定した集合に属することを証明する"

Introduction "限定した集合に属することを証明する。仮定と目標の意味を一つずつ確かめましょう。"

/-- 限定した集合に属することを証明する。 -/
Statement {α : Type*} (A : Set α) (P : α → Prop) (x : α) (hx : x ∈ A) (hp : P x) : x ∈ TextII.restrictSet A P := by
  Hint "所属条件の同値の逆方向を使い、二つの条件を示す目標にします。"
  apply (TextII.memRestrictSet A P x).mpr
  Hint "A への所属と条件 P の証明を連言として組み立てます。"
  exact ⟨hx, hp⟩

NewTheorem TextII.memRestrictSet

Conclusion "限定した集合に属することを証明するを証明できました。"
