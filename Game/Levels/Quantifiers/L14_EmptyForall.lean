import Game.Topics.Quantifiers

World "Quantifiers"
Level 14
Title "空集合についての全称命題"

Introduction "
空集合には元がありません。空集合に属するという仮定から矛盾が導けるため、条件 P の内容にかかわらず全称命題は真です。
"

/-- 空集合についての全称命題。表示された命題を証明してください。 -/
Statement {α : Type*} (P : α → Prop) : ∀ x ∈ (∅ : Set α), P x := by
  Hint "`intro x hx` で元と所属を仮定します。"
  intro x hx
  Hint "前回学んだ `exfalso` でゴールを False にします。"
  exfalso
  Hint "空集合への所属は定義上 False です。`change False at {hx}`。"
  change False at hx
  Hint "`exact {hx}` で矛盾を示します。"
  exact hx

Conclusion "
空集合の場合の全称命題は空虚に真です。P x 自体を無条件に証明したわけではありません。
"
