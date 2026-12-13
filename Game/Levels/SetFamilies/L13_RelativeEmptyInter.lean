import Game.Topics.SetFamilies

World "SetFamilies"
Level 13
Title "全体集合 U を明示した空の共通部分"

Introduction "relInter U A は U への所属と、すべての添字への所属を要求します。添字が空の場合にも U への条件は消えません。"

/-- 全体集合 U を明示した空の共通部分。表示された命題を証明してください。 -/
Statement {α ι : Type*} [IsEmpty ι] (U : Set α) (A : ι → Set α) : TextII.relInter U A = U := by
  Hint "`ext x` で外延性を使います。"
  ext x
  Hint "`change (x ∈ U ∧ ∀ i, x ∈ A i) ↔ x ∈ U` と展開します。"
  change (x ∈ U ∧ ∀ i, x ∈ A i) ↔ x ∈ U
  Hint "`constructor` で二方向に分けます。"
  constructor
  Hint "`intro h` で左辺を仮定します。"
  intro h
  Hint "`exact {h}.1` で U への所属を得ます。"
  exact h.1
  Hint "逆方向です。`intro hu`。"
  intro hu
  Hint "`refine ⟨{hu}, ?_⟩` で U への所属を先に示します。"
  refine ⟨hu, ?_⟩
  Hint "`intro i` で任意の添字を取ります。"
  intro i
  Hint "`exact False.elim (IsEmpty.false {i})` を使います。"
  exact False.elim (IsEmpty.false i)

NewDefinition TextII.relInter

Conclusion "空の共通部分は固定した全体集合 U です。U が型全体の場合は Set.univ になります。"
