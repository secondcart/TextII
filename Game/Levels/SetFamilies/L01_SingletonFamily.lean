import Game.Topics.SetFamilies

World "SetFamilies"
Level 1
Title "集合族：実数を添字とする一点集合"

Introduction "集合族は添字 i に集合 A i を対応させる関数です。singletonFamily t は実数 t だけを含みます。添字と元の型は一般には異なります。"

/-- 集合族：実数を添字とする一点集合。表示された命題を証明してください。 -/
Statement : (2 : ℝ) ∈ TextII.singletonFamily 2 := by
  Hint "を使い、右辺の集合を実数 2 だけからなる一点集合に書き換えます。半角の波括弧で 2 を囲み、集合の型を  と明示してください。"
  Hint (hidden := true) "`change` を使い、右辺の集合を実数 2 だけからなる一点集合に書き換えます。半角の波括弧で 2 を囲み、集合の型を `Set ℝ` と明示してください。"
  change (2 : ℝ) ∈ ({2} : Set ℝ)
  Hint "得られた証明を現在の結論に適用する。"
  Hint (hidden := true) "`exact Set.mem_singleton_iff.mpr rfl` で反射律から一点集合への所属を得ます。"
  exact Set.mem_singleton_iff.mpr rfl

NewDefinition TextII.singletonFamily

Conclusion "集合族は関数であり、異なる添字に同じ集合を対応させても構いません。\n\n### 証明の流れとLeanの対応\n1. 定義上等しい具体的な式に読み替える。 Lean：`change (2 : ℝ) ∈ ({2} : Set ℝ)`\n2. 得られた証明を現在の結論に適用する。 Lean：`exact Set.mem_singleton_iff.mpr rfl`"
