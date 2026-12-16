import Game.Topics.SetFamilies

World "SetFamilies"
Level 10
Title "空の添字型：和集合は空集合"

Introduction "[IsEmpty ι] は添字が存在しないことを表します。IsEmpty.false i は仮に添字 i があれば矛盾を導きます。空の和集合には所属の証人がありません。"

/-- 空の添字型：和集合は空集合。表示された命題を証明してください。 -/
Statement {α ι : Type*} [IsEmpty ι] (A : ι → Set α) : (⋃ i, A i) = ∅ := by
  Hint "対象の等しさを成分ごとの条件に帰着する。"
  Hint (hidden := true) "`ext x` で所属条件を比較します。"
  ext x
  Hint "等式または同値を用いて書き換える。"
  Hint (hidden := true) "`rw [Set.mem_iUnion]` で存在量化へ変換します。"
  rw [Set.mem_iUnion]
  Hint "定義上等しい具体的な式に読み替える。"
  Hint (hidden := true) "`change (∃ i, x ∈ A i) ↔ False` で空集合を展開します。"
  change (∃ i, x ∈ A i) ↔ False
  Hint "結論を構成する条件を個別に示す。"
  Hint (hidden := true) "`constructor` で同値を二方向に分けます。"
  constructor
  Hint "仮定を置くか、任意の対象を固定する。"
  Hint (hidden := true) "`intro h` で存在命題を仮定します。"
  intro h
  Hint "仮定を分解し、必要な証人や条件を取り出す。"
  Hint (hidden := true) "`rcases {h} with ⟨i, hi⟩` で添字を取り出します。"
  rcases h with ⟨i, hi⟩
  Hint "得られた証明を現在の結論に適用する。"
  Hint (hidden := true) "`exact IsEmpty.false {i}` で添字の存在に矛盾します。"
  exact IsEmpty.false i
  Hint "仮定を置くか、任意の対象を固定する。"
  Hint (hidden := true) "逆方向です。`intro hf`。"
  intro hf
  Hint "得られた証明を現在の結論に適用する。"
  Hint (hidden := true) "`exact False.elim {hf}` で矛盾から結論を導きます。"
  exact False.elim hf

NewDefinition IsEmpty
NewTheorem IsEmpty.false

Conclusion "空の和集合は空集合です。所属条件 hi の内容を調べる必要はありません。\n\n### 証明の流れとLeanの対応\n1. 対象の等しさを成分ごとの条件に帰着する。 Lean：`ext x`\n2. 等式または同値を用いて書き換える。 Lean：`rw [Set.mem_iUnion]`\n3. 定義上等しい具体的な式に読み替える。 Lean：`change (∃ i, x ∈ A i) ↔ False`\n4. 結論を構成する条件を個別に示す。 Lean：`constructor`\n5. 仮定を置くか、任意の対象を固定する。 Lean：`intro h`\n6. 仮定を分解し、必要な証人や条件を取り出す。 Lean：`rcases h with ⟨i, hi⟩`\n7. 得られた証明を現在の結論に適用する。 Lean：`exact IsEmpty.false i`\n8. 仮定を置くか、任意の対象を固定する。 Lean：`intro hf`\n9. 得られた証明を現在の結論に適用する。 Lean：`exact False.elim hf`"
