import Game.Topics.Quantifiers

World "Quantifiers"
Level 19
Title "型全体での全称量化の否定"

Introduction "
章末演習の準備です。第12問の所属条件がない場合を証明します。
"

/-- 型全体での全称量化の否定。表示された命題を証明してください。 -/
Statement {α : Type*} (P : α → Prop) : (¬ (∀ x : α, P x)) ↔ (∃ x : α, ¬ P x) := by
  Hint "`constructor` で両方向に分けます。"
  constructor
  Hint "`intro h` で全称命題の否定を仮定します。"
  intro h
  Hint "`by_contra hnone` で反例がないと仮定します。"
  by_contra hnone
  Hint "`apply {h}` で全称命題をゴールにします。"
  apply h
  Hint "`intro x` で任意の元を固定します。"
  intro x
  Hint "`by_contra hx` で P x の否定を仮定します。"
  by_contra hx
  Hint "反例を作って矛盾させます。`exact {hnone} ⟨{x}, {hx}⟩`。"
  exact hnone ⟨x, hx⟩
  Hint "逆方向です。`intro h hall`。"
  intro h hall
  Hint "`rcases {h} with ⟨x, hx⟩` で反例を取り出します。"
  rcases h with ⟨x, hx⟩
  Hint "`exact {hx} ({hall} {x})` で矛盾します。"
  exact hx (hall x)

Conclusion "
この定理を TextII.notAll として再利用します。順方向の背理法は古典論理を用います。
"
