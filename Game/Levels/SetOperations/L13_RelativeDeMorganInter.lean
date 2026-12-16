import Game.Topics.SetOperations

World "SetOperations"
Level 13
Title "相対補集合のDe Morgan：共通部分の否定"

Introduction "定理7.2の第二式。順方向は一般の所属命題の真偽で場合分けするため古典論理を使います。"

/-- 相対補集合のDe Morgan：共通部分の否定。表示された命題を証明してください。 -/
Statement {α : Type*} (U A B : Set α) : U \ (A ∩ B) = (U \ A) ∪ (U \ B) := by
  Hint "古典論理の決定可能性を利用できるようにする。"
  Hint (hidden := true) "`classical` で一般の所属命題の決定可能性を利用します。"
  classical
  Hint "対象の等しさを成分ごとの条件に帰着する。"
  Hint (hidden := true) "`ext x` で外延性を使います。"
  ext x
  Hint "定義上等しい具体的な式に読み替える。"
  Hint (hidden := true) "`change (x ∈ U ∧ ¬ (x ∈ A ∧ x ∈ B)) ↔ ((x ∈ U ∧ x ∉ A) ∨ (x ∈ U ∧ x ∉ B))` と展開します。"
  change (x ∈ U ∧ ¬ (x ∈ A ∧ x ∈ B)) ↔ ((x ∈ U ∧ x ∉ A) ∨ (x ∈ U ∧ x ∉ B))
  Hint "結論を構成する条件を個別に示す。"
  Hint (hidden := true) "`constructor` で二方向に分けます。"
  constructor
  Hint "仮定を置くか、任意の対象を固定する。"
  Hint (hidden := true) "順方向です。`intro h`。"
  intro h
  Hint "仮定を分解し、必要な証人や条件を取り出す。"
  Hint (hidden := true) "`rcases {h} with ⟨hu, hn⟩` で所属と非所属を取り出します。"
  rcases h with ⟨hu, hn⟩
  Hint (strict := true) "命題の真偽で場合分けする。"
  Hint (hidden := true) "`by_cases ha : x ∈ A` で所属の真偽を場合分けします。"
  by_cases ha : x ∈ A
  Hint "A に属する場合は B に属さないことを示します。。"
  Hint (hidden := true) "A に属する場合は B に属さないことを示します。`right`。"
  right
  Hint "現在のゴールに対応する証明操作を行う。"
  Hint (hidden := true) "`refine ⟨{hu}, ?_⟩` で U への所属を渡します。"
  refine ⟨hu, ?_⟩
  Hint "仮定を置くか、任意の対象を固定する。"
  Hint (hidden := true) "`intro hb` で B に属すると仮定します。"
  intro hb
  Hint "得られた証明を現在の結論に適用する。"
  Hint (hidden := true) "`exact {hn} ⟨{ha}, {hb}⟩` で共通部分への所属に矛盾します。"
  exact hn ⟨ha, hb⟩
  Hint "選言の左側を示す。"
  Hint (hidden := true) "A に属さない場合は `left` を使います。"
  left
  Hint "得られた証明を現在の結論に適用する。"
  Hint (hidden := true) "`exact ⟨{hu}, {ha}⟩` で二条件を渡します。"
  exact ⟨hu, ha⟩
  Hint "仮定を置くか、任意の対象を固定する。"
  Hint (hidden := true) "逆方向です。`intro h`。"
  intro h
  Hint "仮定を分解し、必要な証人や条件を取り出す。"
  Hint (hidden := true) "`rcases {h} with ⟨hu, hna⟩ | ⟨hu, hnb⟩` で二つの差集合を場合分けします。"
  rcases h with ⟨hu, hna⟩ | ⟨hu, hnb⟩
  Hint "現在のゴールに対応する証明操作を行う。"
  Hint (hidden := true) "`refine ⟨{hu}, ?_⟩` で U への所属を渡します。"
  refine ⟨hu, ?_⟩
  Hint "仮定を置くか、任意の対象を固定する。"
  Hint (hidden := true) "`intro hab` で共通部分に属すると仮定します。"
  intro hab
  Hint "得られた証明を現在の結論に適用する。"
  Hint (hidden := true) "`exact {hna} {hab}.1` で矛盾を得ます。"
  exact hna hab.1
  Hint "現在のゴールに対応する証明操作を行う。"
  Hint (hidden := true) "もう一方も `refine ⟨{hu}, ?_⟩`。"
  refine ⟨hu, ?_⟩
  Hint "仮定を置くか、任意の対象を固定する。"
  Hint (hidden := true) "`intro hab` で共通部分に属すると仮定します。"
  intro hab
  Hint "得られた証明を現在の結論に適用する。"
  Hint (hidden := true) "`exact {hnb} {hab}.2` で矛盾を得ます。"
  exact hnb hab.2

NewTheorem TextII.relativeDeMorganUnion

Conclusion "逆方向は与えられた選言を分解するだけなので、古典論理は不要です。順方向との違いを確認しましょう。\n\n### 証明の流れとLeanの対応\n1. 古典論理の決定可能性を利用できるようにする。 Lean：`classical`\n2. 対象の等しさを成分ごとの条件に帰着する。 Lean：`ext x`\n3. 定義上等しい具体的な式に読み替える。 Lean：`change (x ∈ U ∧ ¬ (x ∈ A ∧ x ∈ B)) ↔ ((x ∈ U ∧ x ∉ A) ∨ (x ∈ U ∧ x ∉ B))`\n4. 結論を構成する条件を個別に示す。 Lean：`constructor`\n5. 仮定を置くか、任意の対象を固定する。 Lean：`intro h`\n6. 仮定を分解し、必要な証人や条件を取り出す。 Lean：`rcases h with ⟨hu, hn⟩`\n7. 命題の真偽で場合分けする。 Lean：`by_cases ha : x ∈ A`\n8. 選言の右側を示す。 Lean：`right`\n9. 現在のゴールに対応する証明操作を行う。 Lean：`refine ⟨hu, ?_⟩`\n10. 仮定を置くか、任意の対象を固定する。 Lean：`intro hb`\n11. 得られた証明を現在の結論に適用する。 Lean：`exact hn ⟨ha, hb⟩`\n12. 選言の左側を示す。 Lean：`left`\n13. 得られた証明を現在の結論に適用する。 Lean：`exact ⟨hu, ha⟩`\n14. 仮定を置くか、任意の対象を固定する。 Lean：`intro h`\n15. 仮定を分解し、必要な証人や条件を取り出す。 Lean：`rcases h with ⟨hu, hna⟩ | ⟨hu, hnb⟩`\n16. 現在のゴールに対応する証明操作を行う。 Lean：`refine ⟨hu, ?_⟩`\n17. 仮定を置くか、任意の対象を固定する。 Lean：`intro hab`\n18. 得られた証明を現在の結論に適用する。 Lean：`exact hna hab.1`\n19. 現在のゴールに対応する証明操作を行う。 Lean：`refine ⟨hu, ?_⟩`\n20. 仮定を置くか、任意の対象を固定する。 Lean：`intro hab`\n21. 得られた証明を現在の結論に適用する。 Lean：`exact hnb hab.2`"
