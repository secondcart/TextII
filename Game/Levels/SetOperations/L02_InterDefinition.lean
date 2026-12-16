import Game.Topics.SetOperations

World "SetOperations"
Level 2
Title "共通部分の定義"

Introduction "
共通部分は両方に属する元の集合です。前問と比較しましょう。

左側から右側を導くときと、右側から左側を導くときで、使える仮定はどう変わるでしょうか。
"

/-- 共通部分の定義。 -/
Statement {α : Type*} (A B : Set α) (x : α) : x ∈ A ∩ B ↔ x ∈ A ∧ x ∈ B := by
  Hint (strict := true) "共通部分に入る条件は、A にも B にも入ることです。右辺がその定義を述べています。"
  Hint (hidden := true) (strict := true) "入力例　`rfl`"
  rfl

Conclusion "
### 証明を振り返る
共通部分に入るには二つの所属が同時に必要です。一方だけを知っている段階では、まだ共通部分への所属は結論できません。
"
