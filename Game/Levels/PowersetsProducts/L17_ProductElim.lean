import Game.Topics.PowersetsProducts

World "PowersetsProducts"
Level 17
Title "直積から第一成分の所属を取り出す"

Introduction "
p は順序対、`hp` は直積への所属の証明です。`p.1` は第一成分そのものですが、`hp.1` は第一成分が指定された集合に属するという証明です。
"

/-- 直積から第一成分の所属を取り出す。 -/
Statement {α β : Type*} (A : Set α) (B : Set β) (p : α × β) (hp : p ∈ Set.prod A B) : p.1 ∈ A := by
  Hint "{hp}.1 は連言の第一の証明であり、{p}.1 ∈ {A} を与えます。"
  Hint (hidden := true) "入力例　`exact {hp}.1`"
  exact hp.1

Conclusion "
### 証明を振り返る
p が直積に属するという一つの仮定に、二つの所属条件が含まれます。第一成分についての結論には前半だけで十分です。
"
