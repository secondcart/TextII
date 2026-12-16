import Game.Topics.SetFamilies

World "SetFamilies"
Level 24
Title "全体集合 U に関するDe Morgan：第二式"

Introduction "第一式と同様に全体集合 U を保持します。順方向では「すべての A i に属するわけではない」ことから反例の添字を得ます。"

/-- 全体集合 U に関するDe Morgan：第二式。表示された命題を証明してください。 -/
Statement {α ι : Type*} (U : Set α) (A : ι → Set α) : U \ TextII.relInter U A = TextII.relUnion U (fun i => U \ A i) := by
  Hint "対象の等しさを成分ごとの条件に帰着する。"
  Hint (hidden := true) "`ext x` で所属条件を比較します。"
  ext x
  Hint "定義上等しい具体的な式に読み替える。"
  Hint (hidden := true) "`change (x ∈ U ∧ ¬ (x ∈ U ∧ ∀ i, x ∈ A i)) ↔ (x ∈ U ∧ ∃ i, x ∈ U ∧ x ∉ A i)` と定義を展開します。"
  change (x ∈ U ∧ ¬ (x ∈ U ∧ ∀ i, x ∈ A i)) ↔ (x ∈ U ∧ ∃ i, x ∈ U ∧ x ∉ A i)
  Hint "結論を構成する条件を個別に示す。"
  Hint (hidden := true) "`constructor` で二方向に分けます。"
  constructor
  Hint "仮定を置くか、任意の対象を固定する。"
  Hint (hidden := true) "`intro h` で左辺を仮定します。"
  intro h
  Hint "仮定を分解し、必要な証人や条件を取り出す。"
  Hint (hidden := true) "`rcases {h} with ⟨hu, hn⟩` で二条件を取り出します。"
  rcases h with ⟨hu, hn⟩
  Hint "現在のゴールに対応する証明操作を行う。"
  Hint (hidden := true) "`refine ⟨{hu}, ?_⟩` で U への所属を渡します。"
  refine ⟨hu, ?_⟩
  Hint (strict := true) "後で利用する中間結果を証明する。"
  Hint (hidden := true) "`have` で全称命題の否定 hbad を得ます。`fun hall` は全称命題の証明を受け取り hn に渡す関数です。"
  have hbad : ¬ (∀ i, x ∈ A i) := fun hall => hn ⟨hu, hall⟩
  Hint "と同じ考え方で、条件を明示して反例の添字を取り出します。"
  Hint (hidden := true) "`rcases (TextII.notAll _).mp hbad with ⟨i, hi⟩` と同じ考え方で、条件を明示して反例の添字を取り出します。"
  rcases (TextII.notAll (fun i => x ∈ A i)).mp hbad with ⟨i, hi⟩
  Hint "得られた証明を現在の結論に適用する。"
  Hint (hidden := true) "`exact ⟨{i}, {hu}, {hi}⟩` で相対和集合への所属を示します。"
  exact ⟨i, hu, hi⟩
  Hint "仮定を置くか、任意の対象を固定する。"
  Hint (hidden := true) "逆方向です。`intro h`。"
  intro h
  Hint "仮定を分解し、必要な証人や条件を取り出す。"
  Hint (hidden := true) "`rcases {h} with ⟨hu, i, _, hi⟩` で反例を取り出します。"
  rcases h with ⟨hu, i, _, hi⟩
  Hint "現在のゴールに対応する証明操作を行う。"
  Hint (hidden := true) "`refine ⟨{hu}, ?_⟩` で U への所属を渡します。"
  refine ⟨hu, ?_⟩
  Hint "仮定を置くか、任意の対象を固定する。"
  Hint (hidden := true) "`intro hall` で相対共通部分への所属を仮定します。"
  intro hall
  Hint "得られた証明を現在の結論に適用する。"
  Hint (hidden := true) "`exact {hi} ({hall}.2 {i})` で矛盾します。"
  exact hi (hall.2 i)

NewTheorem TextII.relativeComplUnion

Conclusion "第二式も空の添字型を除外する必要はありません。\n\n### 証明の流れとLeanの対応\n1. 対象の等しさを成分ごとの条件に帰着する。 Lean：`ext x`\n2. 定義上等しい具体的な式に読み替える。 Lean：`change (x ∈ U ∧ ¬ (x ∈ U ∧ ∀ i, x ∈ A i)) ↔ (x ∈ U ∧ ∃ i, x ∈ U ∧ x ∉ A i)`\n3. 結論を構成する条件を個別に示す。 Lean：`constructor`\n4. 仮定を置くか、任意の対象を固定する。 Lean：`intro h`\n5. 仮定を分解し、必要な証人や条件を取り出す。 Lean：`rcases h with ⟨hu, hn⟩`\n6. 現在のゴールに対応する証明操作を行う。 Lean：`refine ⟨hu, ?_⟩`\n7. 後で利用する中間結果を証明する。 Lean：`have hbad : ¬ (∀ i, x ∈ A i) := fun hall => hn ⟨hu, hall⟩`\n8. 仮定を分解し、必要な証人や条件を取り出す。 Lean：`rcases (TextII.notAll (fun i => x ∈ A i)).mp hbad with ⟨i, hi⟩`\n9. 得られた証明を現在の結論に適用する。 Lean：`exact ⟨i, hu, hi⟩`\n10. 仮定を置くか、任意の対象を固定する。 Lean：`intro h`\n11. 仮定を分解し、必要な証人や条件を取り出す。 Lean：`rcases h with ⟨hu, i, _, hi⟩`\n12. 現在のゴールに対応する証明操作を行う。 Lean：`refine ⟨hu, ?_⟩`\n13. 仮定を置くか、任意の対象を固定する。 Lean：`intro hall`\n14. 得られた証明を現在の結論に適用する。 Lean：`exact hi (hall.2 i)`"
