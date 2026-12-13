import Game.Topics.SetFamilies

World "SetFamilies"
Level 23
Title "全体集合 U に関するDe Morgan：第一式"

Introduction "教科書の任意の全体集合 U を明示します。両辺に U への所属を残します。relUnion と relInter が U への所属を要求するので、各 A i ⊆ U を追加仮定にする必要はありません。"

/-- 全体集合 U に関するDe Morgan：第一式。表示された命題を証明してください。 -/
Statement {α ι : Type*} (U : Set α) (A : ι → Set α) : U \ TextII.relUnion U A = TextII.relInter U (fun i => U \ A i) := by
  Hint "`ext x` で外延性を利用します。"
  ext x
  Hint "`change (x ∈ U ∧ ¬ (x ∈ U ∧ ∃ i, x ∈ A i)) ↔ (x ∈ U ∧ ∀ i, x ∈ U ∧ x ∉ A i)` で両辺の定義を展開します。"
  change (x ∈ U ∧ ¬ (x ∈ U ∧ ∃ i, x ∈ A i)) ↔ (x ∈ U ∧ ∀ i, x ∈ U ∧ x ∉ A i)
  Hint "`constructor` で二方向に分けます。"
  constructor
  Hint "`intro h` で左辺を仮定します。"
  intro h
  Hint "`rcases {h} with ⟨hu, hn⟩` で U への所属と非所属を得ます。"
  rcases h with ⟨hu, hn⟩
  Hint "`refine ⟨{hu}, ?_⟩` で U への所属を渡します。"
  refine ⟨hu, ?_⟩
  Hint "`intro i` で任意の添字を取ります。"
  intro i
  Hint "`refine ⟨{hu}, ?_⟩` で各相対補集合にも U への所属を渡します。"
  refine ⟨hu, ?_⟩
  Hint "`intro hi` で A i への所属を仮定します。"
  intro hi
  Hint "`exact {hn} ⟨{hu}, ⟨{i}, {hi}⟩⟩` で矛盾します。"
  exact hn ⟨hu, ⟨i, hi⟩⟩
  Hint "逆方向です。`intro h`。"
  intro h
  Hint "`rcases {h} with ⟨hu, hall⟩` で二つの条件を取り出します。"
  rcases h with ⟨hu, hall⟩
  Hint "`refine ⟨{hu}, ?_⟩` で U への所属を渡します。"
  refine ⟨hu, ?_⟩
  Hint "`intro hex` で相対和集合への所属を仮定します。"
  intro hex
  Hint "`rcases {hex} with ⟨_, i, hi⟩` で添字を取り出します。"
  rcases hex with ⟨_, i, hi⟩
  Hint "`exact ({hall} {i}).2 {hi}` で矛盾を得ます。"
  exact (hall i).2 hi

NewTheorem TextII.complIInter

Conclusion "空の添字型の場合にも U への所属が保持されるため成立します。"
