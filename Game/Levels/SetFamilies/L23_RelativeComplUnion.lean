import Game.Topics.SetFamilies

World "SetFamilies"
Level 23
Title "全体集合 U に関するDe Morgan：第一式"

Introduction "教科書の任意の全体集合 U を明示します。両辺に U への所属を残します。relUnion と relInter が U への所属を要求するので、各 A i ⊆ U を追加仮定にする必要はありません。"

/-- 全体集合 U に関するDe Morgan：第一式。表示された命題を証明してください。 -/
Statement {α ι : Type*} (U : Set α) (A : ι → Set α) : U \ TextII.relUnion U A = TextII.relInter U (fun i => U \ A i) := by
  Hint "対象の等しさを成分ごとの条件に帰着する。"
  Hint (hidden := true) "`ext x` で外延性を利用します。"
  ext x
  Hint "定義上等しい具体的な式に読み替える。"
  Hint (hidden := true) "`change (x ∈ U ∧ ¬ (x ∈ U ∧ ∃ i, x ∈ A i)) ↔ (x ∈ U ∧ ∀ i, x ∈ U ∧ x ∉ A i)` で両辺の定義を展開します。"
  change (x ∈ U ∧ ¬ (x ∈ U ∧ ∃ i, x ∈ A i)) ↔ (x ∈ U ∧ ∀ i, x ∈ U ∧ x ∉ A i)
  Hint "結論を構成する条件を個別に示す。"
  Hint (hidden := true) "`constructor` で二方向に分けます。"
  constructor
  Hint "仮定を置くか、任意の対象を固定する。"
  Hint (hidden := true) "`intro h` で左辺を仮定します。"
  intro h
  Hint "仮定を分解し、必要な証人や条件を取り出す。"
  Hint (hidden := true) "`rcases {h} with ⟨hu, hn⟩` で U への所属と非所属を得ます。"
  rcases h with ⟨hu, hn⟩
  Hint "現在のゴールに対応する証明操作を行う。"
  Hint (hidden := true) "`refine ⟨{hu}, ?_⟩` で U への所属を渡します。"
  refine ⟨hu, ?_⟩
  Hint "仮定を置くか、任意の対象を固定する。"
  Hint (hidden := true) "`intro i` で任意の添字を取ります。"
  intro i
  Hint "現在のゴールに対応する証明操作を行う。"
  Hint (hidden := true) "`refine ⟨{hu}, ?_⟩` で各相対補集合にも U への所属を渡します。"
  refine ⟨hu, ?_⟩
  Hint "仮定を置くか、任意の対象を固定する。"
  Hint (hidden := true) "`intro hi` で A i への所属を仮定します。"
  intro hi
  Hint "得られた証明を現在の結論に適用する。"
  Hint (hidden := true) "`exact {hn} ⟨{hu}, ⟨{i}, {hi}⟩⟩` で矛盾します。"
  exact hn ⟨hu, ⟨i, hi⟩⟩
  Hint "仮定を置くか、任意の対象を固定する。"
  Hint (hidden := true) "逆方向です。`intro h`。"
  intro h
  Hint "仮定を分解し、必要な証人や条件を取り出す。"
  Hint (hidden := true) "`rcases {h} with ⟨hu, hall⟩` で二つの条件を取り出します。"
  rcases h with ⟨hu, hall⟩
  Hint "現在のゴールに対応する証明操作を行う。"
  Hint (hidden := true) "`refine ⟨{hu}, ?_⟩` で U への所属を渡します。"
  refine ⟨hu, ?_⟩
  Hint "仮定を置くか、任意の対象を固定する。"
  Hint (hidden := true) "`intro hex` で相対和集合への所属を仮定します。"
  intro hex
  Hint "仮定を分解し、必要な証人や条件を取り出す。"
  Hint (hidden := true) "`rcases {hex} with ⟨_, i, hi⟩` で添字を取り出します。"
  rcases hex with ⟨_, i, hi⟩
  Hint "得られた証明を現在の結論に適用する。"
  Hint (hidden := true) "`exact ({hall} {i}).2 {hi}` で矛盾を得ます。"
  exact (hall i).2 hi

NewTheorem TextII.complIInter

Conclusion "空の添字型の場合にも U への所属が保持されるため成立します。\n\n### 証明の流れとLeanの対応\n1. 対象の等しさを成分ごとの条件に帰着する。 Lean：`ext x`\n2. 定義上等しい具体的な式に読み替える。 Lean：`change (x ∈ U ∧ ¬ (x ∈ U ∧ ∃ i, x ∈ A i)) ↔ (x ∈ U ∧ ∀ i, x ∈ U ∧ x ∉ A i)`\n3. 結論を構成する条件を個別に示す。 Lean：`constructor`\n4. 仮定を置くか、任意の対象を固定する。 Lean：`intro h`\n5. 仮定を分解し、必要な証人や条件を取り出す。 Lean：`rcases h with ⟨hu, hn⟩`\n6. 現在のゴールに対応する証明操作を行う。 Lean：`refine ⟨hu, ?_⟩`\n7. 仮定を置くか、任意の対象を固定する。 Lean：`intro i`\n8. 現在のゴールに対応する証明操作を行う。 Lean：`refine ⟨hu, ?_⟩`\n9. 仮定を置くか、任意の対象を固定する。 Lean：`intro hi`\n10. 得られた証明を現在の結論に適用する。 Lean：`exact hn ⟨hu, ⟨i, hi⟩⟩`\n11. 仮定を置くか、任意の対象を固定する。 Lean：`intro h`\n12. 仮定を分解し、必要な証人や条件を取り出す。 Lean：`rcases h with ⟨hu, hall⟩`\n13. 現在のゴールに対応する証明操作を行う。 Lean：`refine ⟨hu, ?_⟩`\n14. 仮定を置くか、任意の対象を固定する。 Lean：`intro hex`\n15. 仮定を分解し、必要な証人や条件を取り出す。 Lean：`rcases hex with ⟨_, i, hi⟩`\n16. 得られた証明を現在の結論に適用する。 Lean：`exact (hall i).2 hi`"
