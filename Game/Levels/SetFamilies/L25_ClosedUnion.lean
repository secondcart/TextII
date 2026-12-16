import Game.Topics.SetFamilies

World "SetFamilies"
Level 25
Title "演習8.3(1)：閉区間の和集合は実数全体"

Introduction "A_n = [-n,n] の和集合は実数全体です。任意の実数 x を取り、Archimedes性で |x| より大きい正の添字を選びます。"

/-- 演習8.3(1)：閉区間の和集合は実数全体。表示された命題を証明してください。 -/
Statement : (⋃ n, TextII.closedFamily n) = (Set.univ : Set ℝ) := by
  Hint "対象の等しさを成分ごとの条件に帰着する。"
  Hint (hidden := true) "`ext x` で所属条件を比較します。"
  ext x
  Hint "等式または同値を用いて書き換える。"
  Hint (hidden := true) "`rw [Set.mem_iUnion]` で和集合を存在量化にします。"
  rw [Set.mem_iUnion]
  Hint "定義上等しい具体的な式に読み替える。"
  Hint (hidden := true) "`change (∃ n, x ∈ TextII.closedFamily n) ↔ True` で全体集合を展開します。"
  change (∃ n, x ∈ TextII.closedFamily n) ↔ True
  Hint "結論を構成する条件を個別に示す。"
  Hint (hidden := true) "`constructor` で二方向に分けます。"
  constructor
  Hint "仮定を置くか、任意の対象を固定する。"
  Hint (hidden := true) "`intro h` で和集合への所属を仮定します。"
  intro h
  Hint "得られた証明を現在の結論に適用する。"
  Hint (hidden := true) "`exact True.intro` で実数全体への所属を示します。"
  exact True.intro
  Hint "仮定を置くか、任意の対象を固定する。"
  Hint (hidden := true) "逆方向です。`intro h`。"
  intro h
  Hint "仮定を分解し、必要な証人や条件を取り出す。"
  Hint (hidden := true) "`rcases TextII.existsPositiveIndexGt |x| with ⟨n, hn⟩` で |x| より大きい添字を選びます。"
  rcases TextII.existsPositiveIndexGt |x| with ⟨n, hn⟩
  Hint "現在のゴールに対応する証明操作を行う。"
  Hint (hidden := true) "`refine ⟨n, ?_⟩` で証人を指定します。"
  refine ⟨n, ?_⟩
  Hint "定義上等しい具体的な式に読み替える。"
  Hint (hidden := true) "`change -(n.val : ℝ) ≤ x ∧ x ≤ (n.val : ℝ)` で閉区間を展開します。"
  change -(n.val : ℝ) ≤ x ∧ x ≤ (n.val : ℝ)
  Hint (strict := true) "後で利用する中間結果を証明する。"
  Hint (hidden := true) "`have hb := abs_lt.mp hn` で両側の厳密不等式を取り出します。"
  have hb := abs_lt.mp hn
  Hint "結論を構成する条件を個別に示す。"
  Hint (hidden := true) "`constructor` で二つの広義不等式に分けます。"
  constructor
  Hint "得られた証明を現在の結論に適用する。"
  Hint (hidden := true) "`exact le_of_lt {hb}.1` で左端の条件を示します。"
  exact le_of_lt hb.1
  Hint "得られた証明を現在の結論に適用する。"
  Hint (hidden := true) "`exact le_of_lt {hb}.2` で右端の条件を示します。"
  exact le_of_lt hb.2

NewDefinition Set.Icc TextII.closedFamily
NewTheorem TextII.relativeComplInter

Conclusion "Archimedes性で選んだ添字は、x が和集合に属することの証人です。\n\n### 証明の流れとLeanの対応\n1. 対象の等しさを成分ごとの条件に帰着する。 Lean：`ext x`\n2. 等式または同値を用いて書き換える。 Lean：`rw [Set.mem_iUnion]`\n3. 定義上等しい具体的な式に読み替える。 Lean：`change (∃ n, x ∈ TextII.closedFamily n) ↔ True`\n4. 結論を構成する条件を個別に示す。 Lean：`constructor`\n5. 仮定を置くか、任意の対象を固定する。 Lean：`intro h`\n6. 得られた証明を現在の結論に適用する。 Lean：`exact True.intro`\n7. 仮定を置くか、任意の対象を固定する。 Lean：`intro h`\n8. 仮定を分解し、必要な証人や条件を取り出す。 Lean：`rcases TextII.existsPositiveIndexGt |x| with ⟨n, hn⟩`\n9. 現在のゴールに対応する証明操作を行う。 Lean：`refine ⟨n, ?_⟩`\n10. 定義上等しい具体的な式に読み替える。 Lean：`change -(n.val : ℝ) ≤ x ∧ x ≤ (n.val : ℝ)`\n11. 後で利用する中間結果を証明する。 Lean：`have hb := abs_lt.mp hn`\n12. 結論を構成する条件を個別に示す。 Lean：`constructor`\n13. 得られた証明を現在の結論に適用する。 Lean：`exact le_of_lt hb.1`\n14. 得られた証明を現在の結論に適用する。 Lean：`exact le_of_lt hb.2`"
