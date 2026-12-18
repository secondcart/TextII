import Game.Topics.Quantifiers

World "Quantifiers"
Level 20
Title "型全体での存在量化の否定"

Introduction "
今度はゴールを書き換え、第13問の定理を使える形にします。`rw [← 補題]` で、型全体を動く変数に「全体集合に属する」という条件を付けてみましょう。
"

/-- 型全体での存在量化の否定。 -/
Statement {α : Type*} (P : α → Prop) : (¬ (∃ x : α, P x)) ↔ (∀ x : α, ¬ P x) := by
  Hint "左辺の否定の中にある存在命題に注目します。証人の範囲を全体集合と明記する向きに書き換えましょう。"
  Hint (hidden := true) "入力例　`rw [← Set.exists_mem_univ]`"
  rw [← Set.exists_mem_univ]
  Hint "右辺でも同じ範囲を指定します。今度は全称量化についての補題を逆向きに使います。"
  Hint (hidden := true) "入力例　`rw [← Set.forall_mem_univ]`"
  rw [← Set.forall_mem_univ]
  Hint "両辺の集合がそろいました。集合内の存在の否定を扱った第13問の定理を、この全体集合に適用しましょう。"
  Hint (hidden := true) "入力例　`exact TextII.notBExists Set.univ {P}`"
  exact TextII.notBExists Set.univ P

Conclusion "
### 紙の証明
`P` を満たす元が型全体に存在しないことは、全体集合にそのような元が存在しないことと同じです。第13問により、これは全体集合のすべての元で `¬ P x` が成り立つことと同値です。すべての元が全体集合に属するので、`∀ x, ¬ P x` と読めます。

第13問と同じく、存在の否定を扱うこの同値にはどちらの向きにも排中律は要りません。
"
