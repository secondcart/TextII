import Game.Topics.SetFamilies

World "SetFamilies"
Level 19
Title "例8.1前半：原点を中心とする開区間の共通部分"

Introduction "A_n = (-1/n,1/n) の無限個の共通部分は {0} です。x ≠ 0 なら |x| より小さい半径を選べることを使います。逆方向ではすべての半径が正であることを使います。"

/-- 例8.1前半：原点を中心とする開区間の共通部分。表示された命題を証明してください。 -/
Statement : (⋂ n, TextII.centeredOpen n) = ({0} : Set ℝ) := by
  Hint "対象の等しさを成分ごとの条件に帰着する。"
  Hint (hidden := true) "`ext x` で所属条件を比較します。"
  ext x
  Hint "等式または同値を用いて書き換える。"
  Hint (hidden := true) "`rw [Set.mem_iInter, Set.mem_singleton_iff]` で全称量化と等号に変えます。"
  rw [Set.mem_iInter, Set.mem_singleton_iff]
  Hint "結論を構成する条件を個別に示す。"
  Hint (hidden := true) "`constructor` で両方向を証明します。"
  constructor
  Hint "仮定を置くか、任意の対象を固定する。"
  Hint (hidden := true) "`intro hall` で全区間への所属を仮定します。"
  intro hall
  Hint "結論の否定を仮定して矛盾を導く。"
  Hint (hidden := true) "`by_contra hne` で x ≠ 0 と仮定します。"
  by_contra hne
  Hint (strict := true) "後で利用する中間結果を証明する。"
  Hint (hidden := true) "`have hp : 0 < |x| := abs_pos.mpr hne` で絶対値の正性を得ます。"
  have hp : 0 < |x| := abs_pos.mpr hne
  Hint "仮定を分解し、必要な証人や条件を取り出す。"
  Hint (hidden := true) "`rcases TextII.existsRadiusLt |x| hp with ⟨n, hn⟩` で半径が |x| より小さい添字を選びます。"
  rcases TextII.existsRadiusLt |x| hp with ⟨n, hn⟩
  Hint (strict := true) "後で利用する中間結果を証明する。"
  Hint (hidden := true) "`have hx := hall n` でその区間への所属を得ます。"
  have hx := hall n
  Hint "定義上等しい具体的な式に読み替える。"
  Hint (hidden := true) "`change -TextII.radius n < x ∧ x < TextII.radius n at hx` で開区間の条件を展開します。"
  change -TextII.radius n < x ∧ x < TextII.radius n at hx
  Hint (strict := true) "後で利用する中間結果を証明する。"
  Hint (hidden := true) "`have habs : |x| < TextII.radius n := abs_lt.mpr hx` で絶対値の不等式にします。"
  have habs : |x| < TextII.radius n := abs_lt.mpr hx
  Hint "線形の等式・不等式から結論を導く。"
  Hint (hidden := true) "`linarith` で二つの逆向きの厳密不等式に矛盾します。"
  linarith
  Hint "仮定を置くか、任意の対象を固定する。"
  Hint (hidden := true) "逆方向です。`intro hx`。"
  intro hx
  Hint "等しい対象を置き換える。"
  Hint (hidden := true) "`subst x` で x を 0 に置き換えます。"
  subst x
  Hint "仮定を置くか、任意の対象を固定する。"
  Hint (hidden := true) "`intro n` で任意の正の添字を取ります。"
  intro n
  Hint "定義上等しい具体的な式に読み替える。"
  Hint (hidden := true) "`change -TextII.radius n < 0 ∧ 0 < TextII.radius n` で区間の条件を展開します。"
  change -TextII.radius n < 0 ∧ 0 < TextII.radius n
  Hint (strict := true) "後で利用する中間結果を証明する。"
  Hint (hidden := true) "`have hp := TextII.radiusPos n` で半径の正性を得ます。"
  have hp := TextII.radiusPos n
  Hint "結論を構成する条件を個別に示す。"
  Hint (hidden := true) "`constructor` で二つの不等式に分けます。"
  constructor
  Hint "線形の等式・不等式から結論を導く。"
  Hint (hidden := true) "`linarith` で負の半径が0より小さいことを示します。"
  linarith
  Hint "得られた証明を現在の結論に適用する。"
  Hint (hidden := true) "`exact {hp}` で半径の正性を示します。"
  exact hp

NewDefinition TextII.centeredOpen
NewTheorem abs_pos abs_lt TextII.existsRadiusLt

Conclusion "有限個の共通部分が開区間でも、無限個の共通部分は一点集合になることがあります。\n\n### 証明の流れとLeanの対応\n1. 対象の等しさを成分ごとの条件に帰着する。 Lean：`ext x`\n2. 等式または同値を用いて書き換える。 Lean：`rw [Set.mem_iInter, Set.mem_singleton_iff]`\n3. 結論を構成する条件を個別に示す。 Lean：`constructor`\n4. 仮定を置くか、任意の対象を固定する。 Lean：`intro hall`\n5. 結論の否定を仮定して矛盾を導く。 Lean：`by_contra hne`\n6. 後で利用する中間結果を証明する。 Lean：`have hp : 0 < |x| := abs_pos.mpr hne`\n7. 仮定を分解し、必要な証人や条件を取り出す。 Lean：`rcases TextII.existsRadiusLt |x| hp with ⟨n, hn⟩`\n8. 後で利用する中間結果を証明する。 Lean：`have hx := hall n`\n9. 定義上等しい具体的な式に読み替える。 Lean：`change -TextII.radius n < x ∧ x < TextII.radius n at hx`\n10. 後で利用する中間結果を証明する。 Lean：`have habs : |x| < TextII.radius n := abs_lt.mpr hx`\n11. 線形の等式・不等式から結論を導く。 Lean：`linarith`\n12. 仮定を置くか、任意の対象を固定する。 Lean：`intro hx`\n13. 等しい対象を置き換える。 Lean：`subst x`\n14. 仮定を置くか、任意の対象を固定する。 Lean：`intro n`\n15. 定義上等しい具体的な式に読み替える。 Lean：`change -TextII.radius n < 0 ∧ 0 < TextII.radius n`\n16. 後で利用する中間結果を証明する。 Lean：`have hp := TextII.radiusPos n`\n17. 結論を構成する条件を個別に示す。 Lean：`constructor`\n18. 線形の等式・不等式から結論を導く。 Lean：`linarith`\n19. 得られた証明を現在の結論に適用する。 Lean：`exact hp`"
