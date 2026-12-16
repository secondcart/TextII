import Game.Topics.SetFamilies

World "SetFamilies"
Level 22
Title "無限個のDe Morgan：共通部分の補集合"

Introduction "
集合族の De Morgan の法則の第二式。全称量化の否定から反例の存在を得ます。第4ワールドの TextII.notAll を再利用します。一般の全称量化の否定から反例を得る方向は古典論理に依存します。
"

/-- 無限個のDe Morgan：共通部分の補集合。 -/
Statement {α ι : Type*} (A : ι → Set α) : (⋂ i, A i)ᶜ = ⋃ i, (A i)ᶜ := by
  Hint (strict := true) "二つの集合への所属を、同じ元で比較します。"
  Hint (hidden := true) (strict := true) "入力例　`ext x`"
  ext x
  Hint (strict := true) "共通部分の補集合に入ることを、共通部分への所属の否定に直します。"
  Hint (hidden := true) (strict := true) "入力例　`rw [Set.mem_compl_iff]`"
  rw [Set.mem_compl_iff]
  Hint (strict := true) "共通部分は全称、和集合は存在です。左に全称の否定が現れます。"
  Hint (hidden := true) (strict := true) "入力例　`rw [Set.mem_iInter, Set.mem_iUnion]`"
  rw [Set.mem_iInter, Set.mem_iUnion]
  Hint (strict := true) "すべての添字で所属するわけではないなら、所属しない添字が一つあります。全称の否定の同値を使います。"
  Hint (hidden := true) (strict := true) "入力例　`exact TextII.notAll (fun i => {x} ∈ {A} i)`"
  exact TextII.notAll (fun i => x ∈ A i)

NewTheorem TextII.complIUnion

Conclusion "
### 証明を振り返る
共通部分から外れるとは、少なくとも一つ、元を含まない集合があるということです。その添字で補集合に入るので、各補集合の和集合が得られます。
"
