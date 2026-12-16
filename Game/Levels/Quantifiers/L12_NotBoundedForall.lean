import Game.Topics.Quantifiers

World "Quantifiers"
Level 12
Title "全称量化の否定：反例が存在する"

Introduction "
命題4.3の第一式です。左から右には古典論理の背理法を用い、反例がないと仮定して元の全称命題を導きます。
"

/-- 全称量化の否定：反例が存在する。表示された命題を証明してください。 -/
Statement {α : Type*} (A : Set α) (P : α → Prop) : (¬ (∀ x ∈ A, P x)) ↔ (∃ x ∈ A, ¬ P x) := by
  Hint "結論を構成する条件を個別に示す。"
  Hint (hidden := true) "`constructor` で2方向に分けます。"
  constructor
  Hint "仮定を置くか、任意の対象を固定する。"
  Hint (hidden := true) "`intro h` で全称命題の否定を仮定します。"
  intro h
  Hint "結論の否定を仮定して矛盾を導く。"
  Hint (hidden := true) "反例がないと仮定します。`by_contra hnone`。"
  by_contra hnone
  Hint "元の全称命題を証明すれば矛盾します。。"
  Hint (hidden := true) "元の全称命題を証明すれば矛盾します。`apply {h}`。"
  apply h
  Hint "仮定を置くか、任意の対象を固定する。"
  Hint (hidden := true) "`intro x hx` で A の任意の元を取ります。"
  intro x hx
  Hint "結論の否定を仮定して矛盾を導く。"
  Hint (hidden := true) "`by_contra hpx` で P x が偽だと仮定します。"
  by_contra hpx
  Hint "得られた証明を現在の結論に適用する。"
  Hint (hidden := true) "x が反例です。`exact {hnone} ⟨{x}, {hx}, {hpx}⟩`。"
  exact hnone ⟨x, hx, hpx⟩
  Hint "逆方向です。 で反例の存在と全称命題を仮定します。"
  Hint (hidden := true) "逆方向です。`intro h hall` で反例の存在と全称命題を仮定します。"
  intro h hall
  Hint "仮定を分解し、必要な証人や条件を取り出す。"
  Hint (hidden := true) "`rcases {h} with ⟨x, hx, hpx⟩` で反例を得ます。"
  rcases h with ⟨x, hx, hpx⟩
  Hint "全称命題を反例に適用して矛盾を得ます。。"
  Hint (hidden := true) "全称命題を反例に適用して矛盾を得ます。`exact {hpx} ({hall} {x} {hx})`。"
  exact hpx (hall x hx)

Conclusion "
全称量化の否定は範囲を保ったまま存在量化に変わります。順方向は一般に古典論理が必要ですが、逆方向は不要です。
"
