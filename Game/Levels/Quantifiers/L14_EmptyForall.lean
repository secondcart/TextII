import Game.Topics.Quantifiers

World "Quantifiers"
Level 14
Title "空集合についての全称命題"

Introduction "
空集合には元がありません。空集合に属するという仮定から矛盾が導けるため、条件 P の内容にかかわらず全称命題は真です。
"

/-- 空集合についての全称命題。 -/
Statement {α : Type*} (P : α → Prop) : ∀ x ∈ (∅ : Set α), P x := by
  Hint (strict := true) "空集合に属する任意の元について考えます。所属も仮定として受け取ります。"
  Hint (hidden := true) (strict := true) "入力例　`intro x hx`"
  intro x hx
  Hint (strict := true) "空集合には元がいないので、所属の仮定から矛盾を示せます。"
  Hint (hidden := true) (strict := true) "入力例　`exfalso`"
  exfalso
  Hint (strict := true) "空集合に属するとは、定義上、偽である条件を満たすことです。"
  Hint (hidden := true) (strict := true) "入力例　`change False at {hx}`"
  change False at hx
  Hint (strict := true) "所属の仮定を読み替えたものが、必要な矛盾そのものです。"
  Hint (hidden := true) (strict := true) "入力例　`exact {hx}`"
  exact hx

Conclusion "
### 紙の証明
任意の元 x が空集合に入ると仮定する。空集合には元がないので、すでにこの仮定が矛盾している。したがって空集合の元で P に反する例はあり得ず、全称命題が成り立つ。
"
