import Game.Topics.Quantifiers

World "Quantifiers"
Level 14
Title "空集合についての全称命題"

Introduction "
空集合には元がありません。空集合に属するという仮定から矛盾が導けるため、条件 P の内容にかかわらず全称命題は真です。
"

/-- 空集合についての全称命題。表示された命題を証明してください。 -/
Statement {α : Type*} (P : α → Prop) : ∀ x ∈ (∅ : Set α), P x := by
  Hint "仮定を置くか、任意の対象を固定する。"
  Hint (hidden := true) "`intro x hx` で元と所属を仮定します。"
  intro x hx
  Hint "前回学んだ  でゴールを False にします。"
  Hint (hidden := true) "前回学んだ `exfalso` でゴールを False にします。"
  exfalso
  Hint "空集合への所属は定義上 False です。。"
  Hint (hidden := true) "空集合への所属は定義上 False です。`change False at {hx}`。"
  change False at hx
  Hint "得られた証明を現在の結論に適用する。"
  Hint (hidden := true) "`exact {hx}` で矛盾を示します。"
  exact hx

Conclusion "
空集合の場合の全称命題は空虚に真です。P x 自体を無条件に証明したわけではありません。
"
