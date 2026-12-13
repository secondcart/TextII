import Game.Topics.SetOperations

World "SetOperations"
Level 13
Title "相対補集合のDe Morgan：共通部分の否定"

Introduction "定理7.2の第二式。順方向は一般の所属命題の真偽で場合分けするため古典論理を使います。"

/-- 相対補集合のDe Morgan：共通部分の否定。表示された命題を証明してください。 -/
Statement {α : Type*} (U A B : Set α) : U \ (A ∩ B) = (U \ A) ∪ (U \ B) := by
  Hint "`classical` で一般の所属命題の決定可能性を利用します。"
  classical
  Hint "`ext x` で外延性を使います。"
  ext x
  Hint "`change (x ∈ U ∧ ¬ (x ∈ A ∧ x ∈ B)) ↔ ((x ∈ U ∧ x ∉ A) ∨ (x ∈ U ∧ x ∉ B))` と展開します。"
  change (x ∈ U ∧ ¬ (x ∈ A ∧ x ∈ B)) ↔ ((x ∈ U ∧ x ∉ A) ∨ (x ∈ U ∧ x ∉ B))
  Hint "`constructor` で二方向に分けます。"
  constructor
  Hint "順方向です。`intro h`。"
  intro h
  Hint "`rcases {h} with ⟨hu, hn⟩` で所属と非所属を取り出します。"
  rcases h with ⟨hu, hn⟩
  Hint "`by_cases ha : x ∈ A` で所属の真偽を場合分けします。"
  by_cases ha : x ∈ A
  Hint "A に属する場合は B に属さないことを示します。`right`。"
  right
  Hint "`refine ⟨{hu}, ?_⟩` で U への所属を渡します。"
  refine ⟨hu, ?_⟩
  Hint "`intro hb` で B に属すると仮定します。"
  intro hb
  Hint "`exact {hn} ⟨{ha}, {hb}⟩` で共通部分への所属に矛盾します。"
  exact hn ⟨ha, hb⟩
  Hint "A に属さない場合は `left` を使います。"
  left
  Hint "`exact ⟨{hu}, {ha}⟩` で二条件を渡します。"
  exact ⟨hu, ha⟩
  Hint "逆方向です。`intro h`。"
  intro h
  Hint "`rcases {h} with ⟨hu, hna⟩ | ⟨hu, hnb⟩` で二つの差集合を場合分けします。"
  rcases h with ⟨hu, hna⟩ | ⟨hu, hnb⟩
  Hint "`refine ⟨{hu}, ?_⟩` で U への所属を渡します。"
  refine ⟨hu, ?_⟩
  Hint "`intro hab` で共通部分に属すると仮定します。"
  intro hab
  Hint "`exact {hna} {hab}.1` で矛盾を得ます。"
  exact hna hab.1
  Hint "もう一方も `refine ⟨{hu}, ?_⟩`。"
  refine ⟨hu, ?_⟩
  Hint "`intro hab` で共通部分に属すると仮定します。"
  intro hab
  Hint "`exact {hnb} {hab}.2` で矛盾を得ます。"
  exact hnb hab.2

NewTheorem TextII.relativeDeMorganUnion

Conclusion "逆方向は与えられた選言を分解するだけなので、古典論理は不要です。順方向との違いを確認しましょう。"
