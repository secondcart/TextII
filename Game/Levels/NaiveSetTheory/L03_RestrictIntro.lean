import Game.Topics.NaiveSetTheory

open Set

World "NaiveSetTheory"
Level 3
Title "限定した集合に属することを証明する"

Introduction "限定した集合に属することを証明する。仮定と目標の意味を一つずつ確かめましょう。"

/-- 限定した集合に属することを証明する。 -/
Statement {α : Type*} (A : Set α) (P : α → Prop) (x : α) (hx : x ∈ A) (hp : P x) : x ∈ TextII.restrictSet A P := by
  Hint "所属条件の同値の逆方向を使い、二つの条件を示す目標にします。"
  Hint (hidden := true) "入力例：`apply (TextII.memRestrictSet A P x).mpr`。変数名は画面に合わせてください。"
  apply (TextII.memRestrictSet A P x).mpr
  Hint "A への所属と条件 P の証明を連言として組み立てます。"
  Hint (hidden := true) "入力例：`exact ⟨hx, hp⟩`。変数名は画面に合わせてください。"
  exact ⟨hx, hp⟩

NewTheorem TextII.memRestrictSet

Conclusion "限定した集合に属することを証明するを証明できました。\n\n### 証明の流れとLeanの対応\n1. 結論を導く定理の前提を新たな目標とする。 所属条件の同値の逆方向を使い、二つの条件を示す目標にします。 Lean：`apply (TextII.memRestrictSet A P x).mpr`\n2. 得られた証明を現在の結論に適用する。 A への所属と条件 P の証明を連言として組み立てます。 Lean：`exact ⟨hx, hp⟩`"
