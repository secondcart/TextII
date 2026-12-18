import Game.Topics.Quantifiers

World "Quantifiers"
Level 19
Title "型全体での全称量化の否定"

Introduction "
型 `α` のすべての元を含む集合を全体集合といい、Lean では `Set.univ : Set α` と書きます。どの `x : α` もこの集合に属するので、範囲を `Set.univ` に限っても対象は変わりません。

第12問の定理を全体集合に適用し、その結果に `h` と名前を付けましょう。`rw [補題] at h` で、`h` の中から所属条件を一つずつ取り除けます。
"

/-- 型全体での全称量化の否定。 -/
Statement {α : Type*} (P : α → Prop) : (¬ (∀ x : α, P x)) ↔ (∃ x : α, ¬ P x) := by
  Hint (strict := true) "第12問の定理の集合に全体集合を指定します。あとで書き換えられるよう、得られた同値に名前を付けましょう。"
  Hint (hidden := true) (strict := true) "入力例　`have h := TextII.notBForall Set.univ {P}`"
  have h := TextII.notBForall Set.univ P
  Hint "まず `{h}` の左辺です。全体集合のすべての元についての条件を、型全体の全称命題に直します。"
  Hint (hidden := true) "入力例　`rw [Set.forall_mem_univ] at {h}`"
  rw [Set.forall_mem_univ] at h
  Hint "次は `{h}` の右辺です。反例が全体集合に属するという条件も省けます。"
  Hint (hidden := true) "入力例　`rw [Set.exists_mem_univ] at {h}`"
  rw [Set.exists_mem_univ] at h
  Hint "書き換えた `{h}` とゴールを見比べましょう。両辺とも量化の範囲が一致しました。"
  Hint (hidden := true) "入力例　`exact {h}`"
  exact h

NewDefinition Set.univ
NewTheorem Set.forall_mem_univ Set.exists_mem_univ

Conclusion "
### 紙の証明
第12問で `A` を全体集合とします。すべての元がこの集合に属するので、左辺の「集合のどの元でも」は「型のどの元でも」と同じです。右辺の反例にも、集合への所属という制約は残りません。これで型全体についての同値が得られます。

全称の否定から反例を得る順方向では、第12問の証明を通じて排中律を使っています。逆方向は反例に全称命題を適用するだけなので、排中律は要りません。
"
