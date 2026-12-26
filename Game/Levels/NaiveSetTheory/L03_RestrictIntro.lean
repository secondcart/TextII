import Game.Topics.NaiveSetTheory

open Set

World "NaiveSetTheory"
Level 3
Title "二つの条件から所属を示す"

Introduction "
第2問では絞った後の集合から出発しました。今度は `hx : x ∈ A` と `hp : P x` を使って、`x` が絞り込みで残ることをどう示しますか。
"

/-- 二つの条件から所属を示す。 -/
Statement {α : Type*} (A : Set α) (P : α → Prop) (x : α) (hx : x ∈ A) (hp : P x) : x ∈ TextII.restrictSet A P := by
  Hint "第1問の同値を、二条件から所属を得る向きに使いましょう。"
  Hint (hidden := true) "入力例　`apply (TextII.memRestrictSet {A} {P} {x}).mpr`"
  apply (TextII.memRestrictSet A P x).mpr
  Hint "連言の左には `{A}` への所属を、右には `{P}` が成り立つ証明を置きます。"
  Hint (hidden := true) "入力例　`exact ⟨{hx}, {hp}⟩`"
  exact ⟨hx, hp⟩

Conclusion "
### 証明を振り返る
`TextII.memRestrictSet A P x` の `.mpr` は右辺から左辺へ進みます。二つの仮定を `⟨hx, hp⟩` と組にすると、そのまま渡せます。
"
