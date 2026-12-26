import Game.Topics.ZFCAxioms

open Set

World "ZFCAxioms"
Level 2
Title "型付き集合の外延性"

Introduction "
第1問の対象を `Set α` の集合に替えると、仮定 `hExt` に当たる役割をどの定理が果たすでしょうか。
"

/-- 型付き集合の外延性。 -/
Statement {α : Type*} (A B : Set α) (h : ∀ x : α, x ∈ A ↔ x ∈ B) : A = B := by
  Hint "所属条件の同値 `{h}` を直接 `Set.ext` に渡せます。"
  Hint (hidden := true) "入力例　`exact Set.ext {h}`"
  exact Set.ext h

Conclusion "
### 証明を振り返る
`Set.ext h` は、各元についての同値 `h` を集合の等号に変えます。型付きの集合ではこの定理がすでにあるので、関係についての新しい仮定は要りません。
"
