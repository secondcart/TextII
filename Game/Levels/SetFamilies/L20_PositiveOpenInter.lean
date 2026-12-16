import Game.Topics.SetFamilies

World "SetFamilies"
Level 20
Title "例8.1後半：正の開区間の共通部分は空"

Introduction "B_n = (0,1/n) はそれぞれ空ではありませんが、共通部分は空です。0 は最初からどの区間にも属しません。正の x に対して x より小さい半径を選ぶと矛盾します。"

/-- 例8.1後半：正の開区間の共通部分は空。表示された命題を証明してください。 -/
Statement : (⋂ n, TextII.positiveOpen n) = (∅ : Set ℝ) := by
  Hint "対象の等しさを成分ごとの条件に帰着する。"
  Hint (hidden := true) "`ext x` で所属条件を比較します。"
  ext x
  Hint "等式または同値を用いて書き換える。"
  Hint (hidden := true) "`rw [Set.mem_iInter]` で全称量化にします。"
  rw [Set.mem_iInter]
  Hint "定義上等しい具体的な式に読み替える。"
  Hint (hidden := true) "`change (∀ n, x ∈ TextII.positiveOpen n) ↔ False` で空集合を展開します。"
  change (∀ n, x ∈ TextII.positiveOpen n) ↔ False
  Hint "結論を構成する条件を個別に示す。"
  Hint (hidden := true) "`constructor` で両方向を証明します。"
  constructor
  Hint "仮定を置くか、任意の対象を固定する。"
  Hint (hidden := true) "`intro hall` で全区間への所属を仮定します。"
  intro hall
  Hint "仮定を分解し、必要な証人や条件を取り出す。"
  Hint (hidden := true) "`rcases TextII.existsPositiveIndexGt 0 with ⟨k, hk⟩` で一つの正の添字を得ます。"
  rcases TextII.existsPositiveIndexGt 0 with ⟨k, hk⟩
  Hint (strict := true) "後で利用する中間結果を証明する。"
  Hint (hidden := true) "`have h1 := hall k` でその区間への所属を得ます。"
  have h1 := hall k
  Hint "定義上等しい具体的な式に読み替える。"
  Hint (hidden := true) "`change 0 < x ∧ x < TextII.radius k at h1` で x の正性を得ます。"
  change 0 < x ∧ x < TextII.radius k at h1
  Hint "仮定を分解し、必要な証人や条件を取り出す。"
  Hint (hidden := true) "`rcases TextII.existsRadiusLt x h1.1 with ⟨n, hn⟩` で x より半径が小さい添字を選びます。"
  rcases TextII.existsRadiusLt x h1.1 with ⟨n, hn⟩
  Hint (strict := true) "後で利用する中間結果を証明する。"
  Hint (hidden := true) "`have hx := hall n` でその区間への所属を得ます。"
  have hx := hall n
  Hint "定義上等しい具体的な式に読み替える。"
  Hint (hidden := true) "`change 0 < x ∧ x < TextII.radius n at hx` で区間の条件を展開します。"
  change 0 < x ∧ x < TextII.radius n at hx
  Hint "線形の等式・不等式から結論を導く。"
  Hint (hidden := true) "`linarith [hx.2]` で半径と x の大小に矛盾します。"
  linarith [hx.2]
  Hint "仮定を置くか、任意の対象を固定する。"
  Hint (hidden := true) "逆方向です。`intro hf`。"
  intro hf
  Hint "得られた証明を現在の結論に適用する。"
  Hint (hidden := true) "`exact False.elim {hf}` を使います。"
  exact False.elim hf

NewDefinition TextII.positiveOpen
NewTheorem TextII.centeredOpenInter

Conclusion "共通部分は縮んでいく先の点ではなく、すべての集合に実際に属する元を集めたものです。\n\n### 証明の流れとLeanの対応\n1. 対象の等しさを成分ごとの条件に帰着する。 Lean：`ext x`\n2. 等式または同値を用いて書き換える。 Lean：`rw [Set.mem_iInter]`\n3. 定義上等しい具体的な式に読み替える。 Lean：`change (∀ n, x ∈ TextII.positiveOpen n) ↔ False`\n4. 結論を構成する条件を個別に示す。 Lean：`constructor`\n5. 仮定を置くか、任意の対象を固定する。 Lean：`intro hall`\n6. 仮定を分解し、必要な証人や条件を取り出す。 Lean：`rcases TextII.existsPositiveIndexGt 0 with ⟨k, hk⟩`\n7. 後で利用する中間結果を証明する。 Lean：`have h1 := hall k`\n8. 定義上等しい具体的な式に読み替える。 Lean：`change 0 < x ∧ x < TextII.radius k at h1`\n9. 仮定を分解し、必要な証人や条件を取り出す。 Lean：`rcases TextII.existsRadiusLt x h1.1 with ⟨n, hn⟩`\n10. 後で利用する中間結果を証明する。 Lean：`have hx := hall n`\n11. 定義上等しい具体的な式に読み替える。 Lean：`change 0 < x ∧ x < TextII.radius n at hx`\n12. 線形の等式・不等式から結論を導く。 Lean：`linarith [hx.2]`\n13. 仮定を置くか、任意の対象を固定する。 Lean：`intro hf`\n14. 得られた証明を現在の結論に適用する。 Lean：`exact False.elim hf`"
