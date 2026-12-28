import Game.Topics.SetOperations

World "SetOperations"
Level 2
Title "共通部分の定義"

Introduction "
共通部分は二つの集合の両方に属する元を集めます。A にだけ属する元は共通部分にも入るでしょうか。第1問の和集合の条件 `∨` と、共通部分の条件 `∧` を比べてください。
"

/-- 共通部分の定義。 -/
Statement {α : Type*} (A B : Set α) (x : α) : x ∈ A ∩ B ↔ x ∈ A ∧ x ∈ B := by
  Hint "和集合のときと比べて、左辺を定義までたどってみましょう。二つの所属は選言と連言のどちらで結ばれますか。"
  Hint (hidden := true) "入力例　`rfl`"
  rfl

Conclusion "
### 証明を振り返る
共通部分に入るには二つの所属が同時に必要です。一方だけを知っている段階では、まだ共通部分への所属は結論できません。
"
