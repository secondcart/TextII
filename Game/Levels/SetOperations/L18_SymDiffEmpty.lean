import Game.Topics.SetOperations

World "SetOperations"
Level 18
Title "対称差が空集合であるための必要十分条件"

Introduction "対称差が空なら、A だけに属する元も B だけに属する元もありません。順方向では背理法で所属を示し、逆方向では等しい集合の差が空であることを示します。"

/-- 対称差が空集合であるための必要十分条件。表示された命題を証明してください。 -/
Statement {α : Type*} (A B : Set α) : TextII.symDiffLocal A B = ∅ ↔ A = B := by
  Hint "古典論理の決定可能性を利用できるようにする。"
  Hint (hidden := true) "`classical` で任意の所属命題について背理法を使う準備をします。"
  classical
  Hint "結論を構成する条件を個別に示す。"
  Hint (hidden := true) "`constructor` で二方向に分けます。"
  constructor
  Hint "仮定を置くか、任意の対象を固定する。"
  Hint (hidden := true) "順方向です。`intro h`。"
  intro h
  Hint "対象の等しさを成分ごとの条件に帰着する。"
  Hint (hidden := true) "`ext x` で集合の外延性を使います。"
  ext x
  Hint "結論を構成する条件を個別に示す。"
  Hint (hidden := true) "`constructor` で所属条件の同値を二方向に分けます。"
  constructor
  Hint "仮定を置くか、任意の対象を固定する。"
  Hint (hidden := true) "`intro ha` で A に属すると仮定します。"
  intro ha
  Hint "結論の否定を仮定して矛盾を導く。"
  Hint (hidden := true) "`by_contra hnb` で B に属さないと仮定します。"
  by_contra hnb
  Hint (strict := true) "後で利用する中間結果を証明する。"
  Hint (hidden := true) "`have hx : x ∈ TextII.symDiffLocal A B := Or.inl ⟨{ha}, {hnb}⟩` で対称差の元を作ります。"
  have hx : x ∈ TextII.symDiffLocal A B := Or.inl ⟨ha, hnb⟩
  Hint "等式または同値を用いて書き換える。"
  Hint (hidden := true) "`rw [{h}] at {hx}` で対称差を空集合に置き換えます。"
  rw [h] at hx
  Hint "定義上等しい具体的な式に読み替える。"
  Hint (hidden := true) "`change False at {hx}` で空集合への所属を展開します。"
  change False at hx
  Hint "得られた証明を現在の結論に適用する。"
  Hint (hidden := true) "`exact {hx}` で矛盾を得ます。"
  exact hx
  Hint "仮定を置くか、任意の対象を固定する。"
  Hint (hidden := true) "もう一方の含意です。`intro hb`。"
  intro hb
  Hint "結論の否定を仮定して矛盾を導く。"
  Hint (hidden := true) "`by_contra hna` で A に属さないと仮定します。"
  by_contra hna
  Hint (strict := true) "後で利用する中間結果を証明する。"
  Hint (hidden := true) "`have hx : x ∈ TextII.symDiffLocal A B := Or.inr ⟨{hb}, {hna}⟩` で対称差への所属を得ます。"
  have hx : x ∈ TextII.symDiffLocal A B := Or.inr ⟨hb, hna⟩
  Hint "等式または同値を用いて書き換える。"
  Hint (hidden := true) "`rw [{h}] at {hx}` で空集合に置き換えます。"
  rw [h] at hx
  Hint "定義上等しい具体的な式に読み替える。"
  Hint (hidden := true) "`change False at {hx}` で定義を展開します。"
  change False at hx
  Hint "得られた証明を現在の結論に適用する。"
  Hint (hidden := true) "`exact {hx}` で矛盾を得ます。"
  exact hx
  Hint "逆方向です。 で A = B を仮定します。"
  Hint (hidden := true) "逆方向です。`intro h` で A = B を仮定します。"
  intro h
  Hint "等しい対象を置き換える。"
  Hint (hidden := true) "`subst B` で B を A に置き換えます。"
  subst B
  Hint "対象の等しさを成分ごとの条件に帰着する。"
  Hint (hidden := true) "`ext x` で所属の同値を示します。"
  ext x
  Hint "定義上等しい具体的な式に読み替える。"
  Hint (hidden := true) "`change ((x ∈ A ∧ x ∉ A) ∨ (x ∈ A ∧ x ∉ A)) ↔ False` と展開します。"
  change ((x ∈ A ∧ x ∉ A) ∨ (x ∈ A ∧ x ∉ A)) ↔ False
  Hint "結論を構成する条件を個別に示す。"
  Hint (hidden := true) "`constructor` で二方向に分けます。"
  constructor
  Hint "仮定を置くか、任意の対象を固定する。"
  Hint (hidden := true) "`intro hx` で対称差に属すると仮定します。"
  intro hx
  Hint "仮定を分解し、必要な証人や条件を取り出す。"
  Hint (hidden := true) "`rcases {hx} with ⟨ha, hna⟩ | ⟨ha, hna⟩` で場合分けします。"
  rcases hx with ⟨ha, hna⟩ | ⟨ha, hna⟩
  Hint "得られた証明を現在の結論に適用する。"
  Hint (hidden := true) "`exact {hna} {ha}` で矛盾します。"
  exact hna ha
  Hint "得られた証明を現在の結論に適用する。"
  Hint (hidden := true) "もう一方も `exact {hna} {ha}`。"
  exact hna ha
  Hint "残る方向では  で False を仮定します。"
  Hint (hidden := true) "残る方向では `intro hf` で False を仮定します。"
  intro hf
  Hint "得られた証明を現在の結論に適用する。"
  Hint (hidden := true) "`exact False.elim {hf}` で矛盾から結論を得ます。"
  exact False.elim hf

Conclusion "対称差は二つの集合のずれを表します。rw は等号を根拠に書き換え、change は定義上同じ式に変えます。\n\n### 証明の流れとLeanの対応\n1. 古典論理の決定可能性を利用できるようにする。 Lean：`classical`\n2. 結論を構成する条件を個別に示す。 Lean：`constructor`\n3. 仮定を置くか、任意の対象を固定する。 Lean：`intro h`\n4. 対象の等しさを成分ごとの条件に帰着する。 Lean：`ext x`\n5. 結論を構成する条件を個別に示す。 Lean：`constructor`\n6. 仮定を置くか、任意の対象を固定する。 Lean：`intro ha`\n7. 結論の否定を仮定して矛盾を導く。 Lean：`by_contra hnb`\n8. 後で利用する中間結果を証明する。 Lean：`have hx : x ∈ TextII.symDiffLocal A B := Or.inl ⟨ha, hnb⟩`\n9. 等式または同値を用いて書き換える。 Lean：`rw [h] at hx`\n10. 定義上等しい具体的な式に読み替える。 Lean：`change False at hx`\n11. 得られた証明を現在の結論に適用する。 Lean：`exact hx`\n12. 仮定を置くか、任意の対象を固定する。 Lean：`intro hb`\n13. 結論の否定を仮定して矛盾を導く。 Lean：`by_contra hna`\n14. 後で利用する中間結果を証明する。 Lean：`have hx : x ∈ TextII.symDiffLocal A B := Or.inr ⟨hb, hna⟩`\n15. 等式または同値を用いて書き換える。 Lean：`rw [h] at hx`\n16. 定義上等しい具体的な式に読み替える。 Lean：`change False at hx`\n17. 得られた証明を現在の結論に適用する。 Lean：`exact hx`\n18. 仮定を置くか、任意の対象を固定する。 Lean：`intro h`\n19. 等しい対象を置き換える。 Lean：`subst B`\n20. 対象の等しさを成分ごとの条件に帰着する。 Lean：`ext x`\n21. 定義上等しい具体的な式に読み替える。 Lean：`change ((x ∈ A ∧ x ∉ A) ∨ (x ∈ A ∧ x ∉ A)) ↔ False`\n22. 結論を構成する条件を個別に示す。 Lean：`constructor`\n23. 仮定を置くか、任意の対象を固定する。 Lean：`intro hx`\n24. 仮定を分解し、必要な証人や条件を取り出す。 Lean：`rcases hx with ⟨ha, hna⟩ | ⟨ha, hna⟩`\n25. 得られた証明を現在の結論に適用する。 Lean：`exact hna ha`\n26. 得られた証明を現在の結論に適用する。 Lean：`exact hna ha`\n27. 仮定を置くか、任意の対象を固定する。 Lean：`intro hf`\n28. 得られた証明を現在の結論に適用する。 Lean：`exact False.elim hf`"
