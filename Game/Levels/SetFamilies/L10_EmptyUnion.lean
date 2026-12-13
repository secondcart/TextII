import Game.Topics.SetFamilies

World "SetFamilies"
Level 10
Title "空の添字型：和集合は空集合"

Introduction "[IsEmpty ι] は添字が存在しないことを表します。IsEmpty.false i は仮に添字 i があれば矛盾を導きます。空の和集合には所属の証人がありません。"

/-- 空の添字型：和集合は空集合。表示された命題を証明してください。 -/
Statement {α ι : Type*} [IsEmpty ι] (A : ι → Set α) : (⋃ i, A i) = ∅ := by
  Hint "`ext x` で所属条件を比較します。"
  ext x
  Hint "`rw [Set.mem_iUnion]` で存在量化へ変換します。"
  rw [Set.mem_iUnion]
  Hint "`change (∃ i, x ∈ A i) ↔ False` で空集合を展開します。"
  change (∃ i, x ∈ A i) ↔ False
  Hint "`constructor` で同値を二方向に分けます。"
  constructor
  Hint "`intro h` で存在命題を仮定します。"
  intro h
  Hint "`rcases {h} with ⟨i, hi⟩` で添字を取り出します。"
  rcases h with ⟨i, hi⟩
  Hint "`exact IsEmpty.false {i}` で添字の存在に矛盾します。"
  exact IsEmpty.false i
  Hint "逆方向です。`intro hf`。"
  intro hf
  Hint "`exact False.elim {hf}` で矛盾から結論を導きます。"
  exact False.elim hf

NewDefinition IsEmpty
NewTheorem IsEmpty.false

Conclusion "空の和集合は空集合です。所属条件 hi の内容を調べる必要はありません。"
