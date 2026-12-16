import Game.Topics.Quantifiers

World "Quantifiers"
Level 13
Title "存在量化の否定：どの元も満たさない"

Introduction "
命題4.3の第二式です。存在しないという仮定に、条件を満たす具体的な元を渡すと矛盾します。
"

/-- 存在量化の否定：どの元も満たさない。表示された命題を証明してください。 -/
Statement {α : Type*} (A : Set α) (P : α → Prop) : (¬ (∃ x ∈ A, P x)) ↔ (∀ x ∈ A, ¬ P x) := by
  Hint "結論を構成する条件を個別に示す。"
  Hint (hidden := true) "`constructor` で両方向を証明します。"
  constructor
  Hint "順方向です。 で存在の否定と A の元 x、その性質を仮定します。"
  Hint (hidden := true) "順方向です。`intro h x hx hp` で存在の否定と A の元 x、その性質を仮定します。"
  intro h x hx hp
  Hint "x が存在の証人になるので矛盾します。。"
  Hint (hidden := true) "x が存在の証人になるので矛盾します。`exact {h} ⟨{x}, {hx}, {hp}⟩`。"
  exact h ⟨x, hx, hp⟩
  Hint "逆方向です。 で全称命題と存在命題を仮定します。"
  Hint (hidden := true) "逆方向です。`intro h hex` で全称命題と存在命題を仮定します。"
  intro h hex
  Hint "仮定を分解し、必要な証人や条件を取り出す。"
  Hint (hidden := true) "`rcases {hex} with ⟨x, hx, hp⟩` で証人を取り出します。"
  rcases hex with ⟨x, hx, hp⟩
  Hint "得られた証明を現在の結論に適用する。"
  Hint (hidden := true) "全称命題を証人に適用します。`exact {h} {x} {hx} {hp}`。"
  exact h x hx hp

Conclusion "
この同値は両方向とも古典論理を使わず証明できます。
"
