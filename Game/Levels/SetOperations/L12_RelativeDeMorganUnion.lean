import Game.Topics.SetOperations

World "SetOperations"
Level 12
Title "相対補集合のDe Morgan：和集合の否定"

Introduction "定理7.2の第一式。任意の全体集合 U に対して証明します。x ∈ U を両辺に保持し、選言の否定を扱います。A,B が U の部分集合であるという追加仮定は不要です。"

/-- 相対補集合のDe Morgan：和集合の否定。表示された命題を証明してください。 -/
Statement {α : Type*} (U A B : Set α) : U \ (A ∪ B) = (U \ A) ∩ (U \ B) := by
  Hint "対象の等しさを成分ごとの条件に帰着する。"
  Hint (hidden := true) "`ext x` で集合の等号を所属の同値に変えます。"
  ext x
  Hint "定義上等しい具体的な式に読み替える。"
  Hint (hidden := true) "`change (x ∈ U ∧ ¬ (x ∈ A ∨ x ∈ B)) ↔ ((x ∈ U ∧ x ∉ A) ∧ (x ∈ U ∧ x ∉ B))` で定義を展開します。"
  change (x ∈ U ∧ ¬ (x ∈ A ∨ x ∈ B)) ↔ ((x ∈ U ∧ x ∉ A) ∧ (x ∈ U ∧ x ∉ B))
  Hint "結論を構成する条件を個別に示す。"
  Hint (hidden := true) "`constructor` で二方向に分けます。"
  constructor
  Hint "仮定を置くか、任意の対象を固定する。"
  Hint (hidden := true) "順方向です。`intro h`。"
  intro h
  Hint "仮定を分解し、必要な証人や条件を取り出す。"
  Hint (hidden := true) "`rcases {h} with ⟨hu, hn⟩` で U への所属と和集合への非所属を得ます。"
  rcases h with ⟨hu, hn⟩
  Hint "結論を構成する条件を個別に示す。"
  Hint (hidden := true) "`constructor` で二つの差集合に分けます。"
  constructor
  Hint "現在のゴールに対応する証明操作を行う。"
  Hint (hidden := true) "`refine ⟨{hu}, ?_⟩` で既知の所属を先に渡します。"
  refine ⟨hu, ?_⟩
  Hint "仮定を置くか、任意の対象を固定する。"
  Hint (hidden := true) "`intro ha` で A に属すると仮定します。"
  intro ha
  Hint "得られた証明を現在の結論に適用する。"
  Hint (hidden := true) "`exact {hn} (Or.inl {ha})` で和集合への非所属に矛盾します。"
  exact hn (Or.inl ha)
  Hint "現在のゴールに対応する証明操作を行う。"
  Hint (hidden := true) "もう一方にも `refine ⟨{hu}, ?_⟩` を使います。"
  refine ⟨hu, ?_⟩
  Hint "仮定を置くか、任意の対象を固定する。"
  Hint (hidden := true) "`intro hb` で B に属すると仮定します。"
  intro hb
  Hint "得られた証明を現在の結論に適用する。"
  Hint (hidden := true) "`exact {hn} (Or.inr {hb})` で矛盾を得ます。"
  exact hn (Or.inr hb)
  Hint "仮定を置くか、任意の対象を固定する。"
  Hint (hidden := true) "逆方向です。`intro h`。"
  intro h
  Hint "仮定を分解し、必要な証人や条件を取り出す。"
  Hint (hidden := true) "`rcases {h} with ⟨⟨hu, hna⟩, ⟨_, hnb⟩⟩` で入れ子の連言を分解します。"
  rcases h with ⟨⟨hu, hna⟩, ⟨_, hnb⟩⟩
  Hint "現在のゴールに対応する証明操作を行う。"
  Hint (hidden := true) "`refine ⟨{hu}, ?_⟩` で U への所属を渡します。"
  refine ⟨hu, ?_⟩
  Hint "仮定を置くか、任意の対象を固定する。"
  Hint (hidden := true) "`intro hab` で和集合への所属を仮定します。"
  intro hab
  Hint "仮定を分解し、必要な証人や条件を取り出す。"
  Hint (hidden := true) "`rcases {hab} with ha | hb` で場合分けします。"
  rcases hab with ha | hb
  Hint "得られた証明を現在の結論に適用する。"
  Hint (hidden := true) "`exact {hna} {ha}` で A の場合を閉じます。"
  exact hna ha
  Hint "得られた証明を現在の結論に適用する。"
  Hint (hidden := true) "`exact {hnb} {hb}` で B の場合を閉じます。"
  exact hnb hb

Conclusion "両方向とも排中律による場合分けは不要です。U への所属は二つの目標で再利用できます。\n\n### 証明の流れとLeanの対応\n1. 対象の等しさを成分ごとの条件に帰着する。 Lean：`ext x`\n2. 定義上等しい具体的な式に読み替える。 Lean：`change (x ∈ U ∧ ¬ (x ∈ A ∨ x ∈ B)) ↔ ((x ∈ U ∧ x ∉ A) ∧ (x ∈ U ∧ x ∉ B))`\n3. 結論を構成する条件を個別に示す。 Lean：`constructor`\n4. 仮定を置くか、任意の対象を固定する。 Lean：`intro h`\n5. 仮定を分解し、必要な証人や条件を取り出す。 Lean：`rcases h with ⟨hu, hn⟩`\n6. 結論を構成する条件を個別に示す。 Lean：`constructor`\n7. 現在のゴールに対応する証明操作を行う。 Lean：`refine ⟨hu, ?_⟩`\n8. 仮定を置くか、任意の対象を固定する。 Lean：`intro ha`\n9. 得られた証明を現在の結論に適用する。 Lean：`exact hn (Or.inl ha)`\n10. 現在のゴールに対応する証明操作を行う。 Lean：`refine ⟨hu, ?_⟩`\n11. 仮定を置くか、任意の対象を固定する。 Lean：`intro hb`\n12. 得られた証明を現在の結論に適用する。 Lean：`exact hn (Or.inr hb)`\n13. 仮定を置くか、任意の対象を固定する。 Lean：`intro h`\n14. 仮定を分解し、必要な証人や条件を取り出す。 Lean：`rcases h with ⟨⟨hu, hna⟩, ⟨_, hnb⟩⟩`\n15. 現在のゴールに対応する証明操作を行う。 Lean：`refine ⟨hu, ?_⟩`\n16. 仮定を置くか、任意の対象を固定する。 Lean：`intro hab`\n17. 仮定を分解し、必要な証人や条件を取り出す。 Lean：`rcases hab with ha | hb`\n18. 得られた証明を現在の結論に適用する。 Lean：`exact hna ha`\n19. 得られた証明を現在の結論に適用する。 Lean：`exact hnb hb`"
