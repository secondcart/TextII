import Game.Topics.SetFamilies

World "SetFamilies"
Level 2
Title "添字付き和集合の所属条件"

Introduction "
A : ι → Set α は添字の型 ι から集合への関数です。x は α の元、i は ι の元です。和集合への所属は、少なくとも一つの添字が存在することです。
"

/-- 添字付き和集合の所属条件。 -/
Statement {α ι : Type*} (A : ι → Set α) (x : α) : x ∈ (⋃ i, A i) ↔ ∃ i, x ∈ A i := by
  Hint (strict := true) "和集合では一つでも x を含む集合が見つかれば十分です。所属を添字の存在に直す同値を使います。"
  Hint (hidden := true) (strict := true) "入力例　`exact Set.mem_iUnion`"
  exact Set.mem_iUnion

NewTheorem Set.mem_iUnion

Conclusion "
### 証明を振り返る
和集合への所属を示す証拠は、添字一つと、その添字の集合に入るという証明です。二つの集合で使った「または」が、任意個では「ある添字で」に変わります。
"
