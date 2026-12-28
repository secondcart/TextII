import Game.Topics.Sets

World "Sets"
Level 13
Title "空集合は任意の集合の部分集合"

Introduction "
空集合は、どんな集合 A にも含まれるのでしょうか。第4回第14問の「空集合のすべての元」を、今度は `x ∈ A` という条件で考えます。
"

/-- 空集合は任意の集合の部分集合。 -/
Statement {α : Type*} (A : Set α) : (∅ : Set α) ⊆ A := by
  Hint "空集合の元を仮に一つ取ります。所属の仮定だけで何が言えるでしょうか？"
  Hint (hidden := true) "入力例　`intro x hx`"
  intro x hx
  Hint "空集合への所属を定義まで戻すと、偽という命題になります。"
  Hint (hidden := true) "入力例　`change False at {hx}`"
  change False at hx
  Hint "空集合に属するという矛盾から、任意の A への所属が従います。"
  Hint (hidden := true) "入力例　`exact False.elim {hx}`"
  exact False.elim hx

NewTheorem False.elim

Conclusion "
### 証明を振り返る
空集合が A に含まれないなら、空集合に入り A に入らない元が必要です。そもそも空集合に元がないので、このような反例は作れません。
"
