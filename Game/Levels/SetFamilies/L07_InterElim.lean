import Game.Topics.SetFamilies

World "SetFamilies"
Level 7
Title "共通部分の所属を特定の添字に適用する"

Introduction "すべての集合に属しているので、指定された j に対応する集合にも属します。"

/-- 共通部分の所属を特定の添字に適用する。表示された命題を証明してください。 -/
Statement {α ι : Type*} (A : ι → Set α) (x : α) (j : ι) (hx : x ∈ (⋂ i, A i)) : x ∈ A j := by
  Hint "等式または同値を用いて書き換える。"
  Hint (hidden := true) "`rw [Set.mem_iInter] at {hx}` で仮定を全称命題に変えます。"
  rw [Set.mem_iInter] at hx
  Hint "得られた証明を現在の結論に適用する。"
  Hint (hidden := true) "`exact {hx} {j}` で j を代入します。"
  exact hx j

Conclusion "共通部分への所属から必要な添字の条件を取り出せます。\n\n### 証明の流れとLeanの対応\n1. 等式または同値を用いて書き換える。 Lean：`rw [Set.mem_iInter] at hx`\n2. 得られた証明を現在の結論に適用する。 Lean：`exact hx j`"
