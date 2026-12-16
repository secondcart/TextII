import Game.Topics.SetOperations

World "SetOperations"
Level 20
Title "一般の定理を再利用する"

Introduction "
前問と同じ命題を、今度は第12問の一般定理から導きます。相対補集合の全体集合 U に何を代入すればよいか考えてください。
"

/-- 一般の定理を再利用する。 -/
Statement {α : Type*} (A B C : Set α) : A \ (B ∪ C) = (A \ B) ∩ (A \ C) := by
  Hint (strict := true) "相対補集合の De Morgan の法則で、基準の集合を A、そこから除く二集合を B と C にすれば、同じ等式が得られます。"
  Hint (hidden := true) (strict := true) "入力例　`exact TextII.relativeDeMorganUnion {A} {B} {C}`"
  exact TextII.relativeDeMorganUnion A B C

Conclusion "
### 紙の証明
全体集合を U とする相対補集合の公式で U に A、残る二集合に B と C を代入します。得られる等式が求める結論です。このように全称命題は具体的な場合にそのまま使えます。
"
