import Game.Topics.Sets

namespace TextII

/-- 対称差の講義用定義。 -/
def symDiffLocal {α : Type*} (A B : Set α) : Set α := (A \ B) ∪ (B \ A)

/-- 相対補集合のDe Morgan：和集合の否定。 -/
theorem relativeDeMorganUnion {α : Type*} (U A B : Set α) : U \ (A ∪ B) = (U \ A) ∩ (U \ B) := by
  ext x
  simp only [Set.mem_sdiff, Set.mem_union, Set.mem_inter_iff]
  constructor
  intro h
  rcases h with ⟨hu, hn⟩
  constructor
  refine ⟨hu, ?_⟩
  intro ha
  exact hn (Or.inl ha)
  refine ⟨hu, ?_⟩
  intro hb
  exact hn (Or.inr hb)
  intro h
  rcases h with ⟨⟨hu, hna⟩, ⟨_, hnb⟩⟩
  refine ⟨hu, ?_⟩
  intro hab
  rcases hab with ha | hb
  apply hna
  exact ha
  apply hnb
  exact hb

/-- 相対補集合のDe Morgan：共通部分の否定。 -/
theorem relativeDeMorganInter {α : Type*} (U A B : Set α) : U \ (A ∩ B) = (U \ A) ∪ (U \ B) := by
  ext x
  simp only [Set.mem_sdiff, Set.mem_union, Set.mem_inter_iff]
  constructor
  intro h
  rcases h with ⟨hu, hn⟩
  by_cases ha : x ∈ A
  right
  refine ⟨hu, ?_⟩
  intro hb
  exact hn ⟨ha, hb⟩
  left
  exact ⟨hu, ha⟩
  intro h
  rcases h with ⟨hu, hna⟩ | ⟨hu, hnb⟩
  refine ⟨hu, ?_⟩
  intro hab
  exact hna hab.1
  refine ⟨hu, ?_⟩
  intro hab
  exact hnb hab.2

/-- 分配法則：共通部分が外側。 -/
theorem interDistribUnion {α : Type*} (A B C : Set α) : A ∩ (B ∪ C) = (A ∩ B) ∪ (A ∩ C) := by
  ext x
  simp only [Set.mem_inter_iff, Set.mem_union]
  constructor
  intro h
  rcases h with ⟨ha, hbc⟩
  rcases hbc with hb | hc
  left
  exact ⟨ha, hb⟩
  right
  exact ⟨ha, hc⟩
  intro h
  rcases h with ⟨ha, hb⟩ | ⟨ha, hc⟩
  exact ⟨ha, Or.inl hb⟩
  exact ⟨ha, Or.inr hc⟩

/-- 分配法則：和集合が外側。 -/
theorem unionDistribInter {α : Type*} (A B C : Set α) : A ∪ (B ∩ C) = (A ∪ B) ∩ (A ∪ C) := by
  ext x
  simp only [Set.mem_inter_iff, Set.mem_union]
  constructor
  intro h
  rcases h with ha | ⟨hb, hc⟩
  exact ⟨Or.inl ha, Or.inl ha⟩
  exact ⟨Or.inr hb, Or.inr hc⟩
  intro h
  rcases h with ⟨hab, hac⟩
  rcases hab with ha | hb
  exact Or.inl ha
  rcases hac with ha | hc
  exact Or.inl ha
  exact Or.inr ⟨hb, hc⟩

/-- 対称差が空集合であるための必要十分条件。 -/
theorem symDiffEmptyIff {α : Type*} (A B : Set α) : TextII.symDiffLocal A B = ∅ ↔ A = B := by
  constructor
  intro h
  ext x
  constructor
  intro ha
  by_contra hnb
  have hx : x ∈ TextII.symDiffLocal A B := Or.inl ⟨ha, hnb⟩
  rw [h] at hx
  exact hx
  intro hb
  by_contra hna
  have hx : x ∈ TextII.symDiffLocal A B := Or.inr ⟨hb, hna⟩
  rw [h] at hx
  exact hx
  intro h
  subst B
  ext x
  constructor
  intro hx
  rcases hx with ⟨ha, hna⟩ | hright
  exact hna ha
  rcases hright with ⟨hb, hnb⟩
  exact hnb hb
  intro hf
  exact False.elim hf

end TextII

/--
`TextII.symDiffLocal A B = (A \ B) ∪ (B \ A)`

対称差はどちらか一方にだけ属する元の集合です。`unfold TextII.symDiffLocal` で差集合の和に展開できます。
-/
DefinitionDoc TextII.symDiffLocal as "対称差（symDiffLocal）"
/--
`TextII.relativeDeMorganUnion U A B : U \ (A ∪ B) = (U \ A) ∩ (U \ B)`

和集合を除く法則です。例えば `exact TextII.relativeDeMorganUnion A B C` で基準の集合を A とした等式が得られます。`rw [TextII.relativeDeMorganUnion]` で左辺を右辺に直すこともできます。排中律は不要です。
-/
TheoremDoc TextII.relativeDeMorganUnion as "relativeDeMorganUnion"
/--
`TextII.relativeDeMorganInter U A B : U \ (A ∩ B) = (U \ A) ∪ (U \ B)`

共通部分を除く法則です。`rw [TextII.relativeDeMorganInter U A B]` で書き換えられます。左から右への所属では排中律を使った証明です。
-/
TheoremDoc TextII.relativeDeMorganInter as "relativeDeMorganInter"
/--
`TextII.interDistribUnion A B C : A ∩ (B ∪ C) = (A ∩ B) ∪ (A ∩ C)`

外側が共通部分の分配法則です。`rw [TextII.interDistribUnion A B C]` で分配し、`rw [← TextII.interDistribUnion A B C]` で共通条件をくくれます。
-/
TheoremDoc TextII.interDistribUnion as "interDistribUnion"
/--
`TextII.unionDistribInter A B C : A ∪ (B ∩ C) = (A ∪ B) ∩ (A ∪ C)`

外側が和集合の分配法則です。`rw [TextII.unionDistribInter A B C]` で分配します。既にある選言を分ける証明なので排中律は不要です。
-/
TheoremDoc TextII.unionDistribInter as "unionDistribInter"
/--
`TextII.symDiffEmptyIff A B : TextII.symDiffLocal A B = ∅ ↔ A = B`

対称差が空であることと集合の等号は同値です。対称差が空という仮定 h から `exact (TextII.symDiffEmptyIff A B).mp h` で集合の等号を得ます。逆向きには `(TextII.symDiffEmptyIff A B).mpr h` を使います（この場合 h は A = B）。
-/
TheoremDoc TextII.symDiffEmptyIff as "symDiffEmptyIff"
