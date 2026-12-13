import Game.Topics.SetFamilies

World "SetFamilies"
Level 22
Title "無限個のDe Morgan：共通部分の補集合"

Introduction "定理8.2の第二式。全称量化の否定から反例の存在を得ます。第4ワールドの TextII.notAll を再利用します。一般の全称量化の否定から反例を得る方向は古典論理に依存します。"

/-- 無限個のDe Morgan：共通部分の補集合。表示された命題を証明してください。 -/
Statement {α ι : Type*} (A : ι → Set α) : (⋂ i, A i)ᶜ = ⋃ i, (A i)ᶜ := by
  Hint "`ext x` で所属条件を比較します。"
  ext x
  Hint "`change (¬ (x ∈ (⋂ i, A i))) ↔ x ∈ (⋃ i, (A i)ᶜ)` で左の補集合を展開します。"
  change (¬ (x ∈ (⋂ i, A i))) ↔ x ∈ (⋃ i, (A i)ᶜ)
  Hint "`rw [Set.mem_iInter, Set.mem_iUnion]` で量化記号にします。"
  rw [Set.mem_iInter, Set.mem_iUnion]
  Hint "`change (¬ (∀ i, x ∈ A i)) ↔ ∃ i, x ∉ A i` と展開します。"
  change (¬ (∀ i, x ∈ A i)) ↔ ∃ i, x ∉ A i
  Hint "`exact TextII.notAll _` と同じ考え方で、条件を関数として指定して既習の量化の否定を使います。"
  exact TextII.notAll (fun i => x ∈ A i)

NewTheorem TextII.complIUnion

Conclusion "集合版のDe Morganの法則は量化記号の否定に帰着されます。"
