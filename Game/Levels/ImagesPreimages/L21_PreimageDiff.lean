import Game.Topics.ImagesPreimages

open Set

World "ImagesPreimages"
Level 21
Title "差集合の逆像"

Introduction "
第19問と第20問の考えを合わせます。C から D を取り除いた部分に届くために、出力が満たすべき二条件は何でしょうか。
"

/-- 差集合の逆像。 -/
Statement {α β : Type*} (f : α → β) (C D : Set β) : f ⁻¹' (C \ D) = (f ⁻¹' C) \ (f ⁻¹' D) := by
  Hint "集合の外延性で、任意の入力 x について左右の所属条件を比べましょう。"
  Hint (hidden := true) "入力例　`ext x`"
  ext x
  Hint "左の集合への所属と右の集合への非所属を、両辺で同じ順に読んでみましょう。"
  Hint (hidden := true) "入力例　`rfl`"
  rfl

Conclusion "
### 証明を振り返る
両辺の所属条件は `f x ∈ C ∧ f x ∉ D` です。第18〜21問では同じ出力に対する論理式を読み替えただけで、排中律は使いませんでした。像の場合にも、両辺で同じ入力を使えるか考えてみましょう。
"
