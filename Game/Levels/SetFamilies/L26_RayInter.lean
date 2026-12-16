import Game.Topics.SetFamilies

World "SetFamilies"
Level 26
Title "演習8.3(2)：半無限区間の共通部分は空"

Introduction "B_n = [n,∞) の共通部分は空です。すべての n に対して n ≤ x が成り立つと仮定し、x より大きな添字を選んで矛盾を導きます。"

/-- 演習8.3(2)：半無限区間の共通部分は空。表示された命題を証明してください。 -/
Statement : (⋂ n, TextII.rayFamily n) = (∅ : Set ℝ) := by
  Hint "対象の等しさを成分ごとの条件に帰着する。"
  Hint (hidden := true) "`ext x` で外延性を使います。"
  ext x
  Hint "等式または同値を用いて書き換える。"
  Hint (hidden := true) "`rw [Set.mem_iInter]` で全称量化にします。"
  rw [Set.mem_iInter]
  Hint "定義上等しい具体的な式に読み替える。"
  Hint (hidden := true) "`change (∀ n, x ∈ TextII.rayFamily n) ↔ False` で空集合を展開します。"
  change (∀ n, x ∈ TextII.rayFamily n) ↔ False
  Hint "結論を構成する条件を個別に示す。"
  Hint (hidden := true) "`constructor` で二方向に分けます。"
  constructor
  Hint "仮定を置くか、任意の対象を固定する。"
  Hint (hidden := true) "`intro hall` で全区間への所属を仮定します。"
  intro hall
  Hint "仮定を分解し、必要な証人や条件を取り出す。"
  Hint (hidden := true) "`rcases TextII.existsPositiveIndexGt x with ⟨n, hn⟩` で x より大きい添字を選びます。"
  rcases TextII.existsPositiveIndexGt x with ⟨n, hn⟩
  Hint (strict := true) "後で利用する中間結果を証明する。"
  Hint (hidden := true) "`have hx := hall n` でその区間への所属を得ます。"
  have hx := hall n
  Hint "定義上等しい具体的な式に読み替える。"
  Hint (hidden := true) "`change (n.val : ℝ) ≤ x at hx` で半無限区間を展開します。"
  change (n.val : ℝ) ≤ x at hx
  Hint "線形の等式・不等式から結論を導く。"
  Hint (hidden := true) "`linarith` で x < n と n ≤ x の矛盾を示します。"
  linarith
  Hint "仮定を置くか、任意の対象を固定する。"
  Hint (hidden := true) "逆方向です。`intro hf`。"
  intro hf
  Hint "得られた証明を現在の結論に適用する。"
  Hint (hidden := true) "`exact False.elim {hf}` を使います。"
  exact False.elim hf

NewDefinition Set.Ici TextII.rayFamily

Conclusion "Archimedes性で選んだ添字は、全称命題に対する反例です。前問の存在の証人との違いを確認しましょう。\n\n### 証明の流れとLeanの対応\n1. 対象の等しさを成分ごとの条件に帰着する。 Lean：`ext x`\n2. 等式または同値を用いて書き換える。 Lean：`rw [Set.mem_iInter]`\n3. 定義上等しい具体的な式に読み替える。 Lean：`change (∀ n, x ∈ TextII.rayFamily n) ↔ False`\n4. 結論を構成する条件を個別に示す。 Lean：`constructor`\n5. 仮定を置くか、任意の対象を固定する。 Lean：`intro hall`\n6. 仮定を分解し、必要な証人や条件を取り出す。 Lean：`rcases TextII.existsPositiveIndexGt x with ⟨n, hn⟩`\n7. 後で利用する中間結果を証明する。 Lean：`have hx := hall n`\n8. 定義上等しい具体的な式に読み替える。 Lean：`change (n.val : ℝ) ≤ x at hx`\n9. 線形の等式・不等式から結論を導く。 Lean：`linarith`\n10. 仮定を置くか、任意の対象を固定する。 Lean：`intro hf`\n11. 得られた証明を現在の結論に適用する。 Lean：`exact False.elim hf`"
