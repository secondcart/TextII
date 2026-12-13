import Game.Topics.Quantifiers

World "Quantifiers"
Level 20
Title "型全体での存在量化の否定"

Introduction "
第13問から所属条件を除いた形です。後で多重量化の否定に使います。
"

/-- 型全体での存在量化の否定。表示された命題を証明してください。 -/
Statement {α : Type*} (P : α → Prop) : (¬ (∃ x : α, P x)) ↔ (∀ x : α, ¬ P x) := by
  Hint "`constructor` で2方向に分けます。"
  constructor
  Hint "`intro h x hx` で存在の否定と任意の証人候補、その性質を仮定します。"
  intro h x hx
  Hint "`exact {h} ⟨{x}, {hx}⟩` で矛盾します。"
  exact h ⟨x, hx⟩
  Hint "逆方向です。`intro h hex`。"
  intro h hex
  Hint "`rcases {hex} with ⟨x, hx⟩` で証人を得ます。"
  rcases hex with ⟨x, hx⟩
  Hint "`exact {h} {x} {hx}` で矛盾します。"
  exact h x hx

Conclusion "
この定理を TextII.notExists として再利用します。
"
