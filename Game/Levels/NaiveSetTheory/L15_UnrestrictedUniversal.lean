import Game.Topics.NaiveSetTheory

open Set

World "NaiveSetTheory"
Level 15
Title "無制限な内包を仮定すると普遍集合が得られる"

Introduction "無制限な内包を仮定すると普遍集合が得られる。仮定と目標の意味を一つずつ確かめましょう。"

/-- 無制限な内包を仮定すると普遍集合が得られる。 -/
Statement {U : Type*} (E : U → U → Prop) (h : TextII.Unrestricted E) : ∃ V : U, ∀ x : U, E x V := by
  Hint "すべての対象が満たす条件 x = x を選びます。"
  rcases h (fun x => x = x) with ⟨V, hV⟩
  Hint "V を存在命題の証人に選びます。"
  refine ⟨V, ?_⟩
  Hint "任意の対象を取ります。"
  intro x
  Hint "反射律と同値の逆方向で所属を証明します。"
  exact (hV x).mpr rfl


Conclusion "これは内包原理を仮定した場合の帰結であり、普遍集合が無条件に存在するという主張ではありません。"
