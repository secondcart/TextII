import Game.Topics.SetFamilies

World "SetFamilies"
Level 24
Title "全体集合 U に関するDe Morgan：第二式"

Introduction "第一式と同様に全体集合 U を保持します。順方向では「すべての A i に属するわけではない」ことから反例の添字を得ます。"

/-- 全体集合 U に関するDe Morgan：第二式。表示された命題を証明してください。 -/
Statement {α ι : Type*} (U : Set α) (A : ι → Set α) : U \ TextII.relInter U A = TextII.relUnion U (fun i => U \ A i) := by
  Hint "`ext x` で所属条件を比較します。"
  ext x
  Hint "`change (x ∈ U ∧ ¬ (x ∈ U ∧ ∀ i, x ∈ A i)) ↔ (x ∈ U ∧ ∃ i, x ∈ U ∧ x ∉ A i)` と定義を展開します。"
  change (x ∈ U ∧ ¬ (x ∈ U ∧ ∀ i, x ∈ A i)) ↔ (x ∈ U ∧ ∃ i, x ∈ U ∧ x ∉ A i)
  Hint "`constructor` で二方向に分けます。"
  constructor
  Hint "`intro h` で左辺を仮定します。"
  intro h
  Hint "`rcases {h} with ⟨hu, hn⟩` で二条件を取り出します。"
  rcases h with ⟨hu, hn⟩
  Hint "`refine ⟨{hu}, ?_⟩` で U への所属を渡します。"
  refine ⟨hu, ?_⟩
  Hint "`have` で全称命題の否定 hbad を得ます。`fun hall` は全称命題の証明を受け取り hn に渡す関数です。"
  have hbad : ¬ (∀ i, x ∈ A i) := fun hall => hn ⟨hu, hall⟩
  Hint "`rcases (TextII.notAll _).mp hbad with ⟨i, hi⟩` と同じ考え方で、条件を明示して反例の添字を取り出します。"
  rcases (TextII.notAll (fun i => x ∈ A i)).mp hbad with ⟨i, hi⟩
  Hint "`exact ⟨{i}, {hu}, {hi}⟩` で相対和集合への所属を示します。"
  exact ⟨i, hu, hi⟩
  Hint "逆方向です。`intro h`。"
  intro h
  Hint "`rcases {h} with ⟨hu, i, _, hi⟩` で反例を取り出します。"
  rcases h with ⟨hu, i, _, hi⟩
  Hint "`refine ⟨{hu}, ?_⟩` で U への所属を渡します。"
  refine ⟨hu, ?_⟩
  Hint "`intro hall` で相対共通部分への所属を仮定します。"
  intro hall
  Hint "`exact {hi} ({hall}.2 {i})` で矛盾します。"
  exact hi (hall.2 i)

NewTheorem TextII.relativeComplUnion

Conclusion "第二式も空の添字型を除外する必要はありません。"
