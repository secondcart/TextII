import Game.Topics.NaiveSetTheory

open Set

World "NaiveSetTheory"
Level 3
Title "限定した集合に属することを証明する"

Introduction "
まず調べる範囲 A があり、その中で条件 P を満たす元を集めます。元が入らない理由として、A の外にいる場合と P が偽の場合を区別しましょう。

所属条件の同値の逆方向を使い、二つの条件を示す目標にします。
"

/-- 限定した集合に属することを証明する。 -/
Statement {α : Type*} (A : Set α) (P : α → Prop) (x : α) (hx : x ∈ A) (hp : P x) : x ∈ TextII.restrictSet A P := by
  Hint (strict := true) "所属条件の同値の逆方向を使い、二つの条件を示す目標にします。"
  Hint (hidden := true) (strict := true) "入力例　`apply (TextII.memRestrictSet {A} {P} {x}).mpr`"
  apply (TextII.memRestrictSet A P x).mpr
  Hint (strict := true) "{A} への所属と条件 {P} の証明を連言として組み立てます。"
  Hint (hidden := true) (strict := true) "入力例　`exact ⟨{hx}, {hp}⟩`"
  exact ⟨hx, hp⟩

NewTheorem TextII.memRestrictSet

Conclusion "
### 証明を振り返る
もとの集合への所属と追加の条件がそろえば、両者を組にして絞り込み後の所属を示せます。
"
