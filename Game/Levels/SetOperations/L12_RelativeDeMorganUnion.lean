import Game.Topics.SetOperations

World "SetOperations"
Level 12
Title "相対補集合のDe Morgan：和集合の否定"

Introduction "定理7.2の第一式。任意の全体集合 U に対して証明します。x ∈ U を両辺に保持し、選言の否定を扱います。A,B が U の部分集合であるという追加仮定は不要です。"

/-- 相対補集合のDe Morgan：和集合の否定。表示された命題を証明してください。 -/
Statement {α : Type*} (U A B : Set α) : U \ (A ∪ B) = (U \ A) ∩ (U \ B) := by
  Hint "`ext x` で集合の等号を所属の同値に変えます。"
  ext x
  Hint "`change (x ∈ U ∧ ¬ (x ∈ A ∨ x ∈ B)) ↔ ((x ∈ U ∧ x ∉ A) ∧ (x ∈ U ∧ x ∉ B))` で定義を展開します。"
  change (x ∈ U ∧ ¬ (x ∈ A ∨ x ∈ B)) ↔ ((x ∈ U ∧ x ∉ A) ∧ (x ∈ U ∧ x ∉ B))
  Hint "`constructor` で二方向に分けます。"
  constructor
  Hint "順方向です。`intro h`。"
  intro h
  Hint "`rcases {h} with ⟨hu, hn⟩` で U への所属と和集合への非所属を得ます。"
  rcases h with ⟨hu, hn⟩
  Hint "`constructor` で二つの差集合に分けます。"
  constructor
  Hint "`refine ⟨{hu}, ?_⟩` で既知の所属を先に渡します。"
  refine ⟨hu, ?_⟩
  Hint "`intro ha` で A に属すると仮定します。"
  intro ha
  Hint "`exact {hn} (Or.inl {ha})` で和集合への非所属に矛盾します。"
  exact hn (Or.inl ha)
  Hint "もう一方にも `refine ⟨{hu}, ?_⟩` を使います。"
  refine ⟨hu, ?_⟩
  Hint "`intro hb` で B に属すると仮定します。"
  intro hb
  Hint "`exact {hn} (Or.inr {hb})` で矛盾を得ます。"
  exact hn (Or.inr hb)
  Hint "逆方向です。`intro h`。"
  intro h
  Hint "`rcases {h} with ⟨⟨hu, hna⟩, ⟨_, hnb⟩⟩` で入れ子の連言を分解します。"
  rcases h with ⟨⟨hu, hna⟩, ⟨_, hnb⟩⟩
  Hint "`refine ⟨{hu}, ?_⟩` で U への所属を渡します。"
  refine ⟨hu, ?_⟩
  Hint "`intro hab` で和集合への所属を仮定します。"
  intro hab
  Hint "`rcases {hab} with ha | hb` で場合分けします。"
  rcases hab with ha | hb
  Hint "`exact {hna} {ha}` で A の場合を閉じます。"
  exact hna ha
  Hint "`exact {hnb} {hb}` で B の場合を閉じます。"
  exact hnb hb

Conclusion "両方向とも排中律による場合分けは不要です。U への所属は二つの目標で再利用できます。"
