import Game.Topics.Bijections

World "Bijections"
Level 5
Title "全射と像が終域に一致すること"

Introduction "
単射は同じ出力を生む入力が高々一つであること、全射は各出力に少なくとも一つ入力があることです。

第13ワールドの像 Set.range を用いて全射の定義を別の形で表現します。
"

/-- 全射と像が終域に一致すること。 -/
Statement {α β : Type*} (f : α → β) : Function.Surjective f ↔ Set.range f = Set.univ := by
  Hint (strict := true) "同値を二方向に分けます。最初は `Function.Surjective {f} → range {f} = univ` です。"
  Hint (hidden := true) (strict := true) "入力例　`constructor`"
  constructor
  Hint (strict := true) "含意の前提を仮定に移し、結論を目標に残します。"
  Hint (hidden := true) (strict := true) "入力例　`intro hf`"
  intro hf
  Hint (strict := true) "集合の等号を所属条件の同値に帰着します。"
  Hint (hidden := true) (strict := true) "入力例　`apply Set.ext`"
  apply Set.ext
  Hint (strict := true) "終域の任意の元 y を取ります。"
  Hint (hidden := true) (strict := true) "入力例　`intro y`"
  intro y
  Hint (strict := true) "同値を二方向に分けます。最初は `{y} ∈ range {f} → {y} ∈ univ` です。"
  Hint (hidden := true) (strict := true) "入力例　`constructor`"
  constructor
  Hint (strict := true) "像に属すると仮定します。"
  Hint (hidden := true) (strict := true) "入力例　`intro hy`"
  intro hy
  Hint (strict := true) "終域全体への所属は常に成立します。"
  Hint (hidden := true) (strict := true) "入力例　`exact True.intro`"
  exact True.intro
  Hint (strict := true) "終域全体への所属を仮定します。"
  Hint (hidden := true) (strict := true) "入力例　`intro hy`"
  intro hy
  Hint (strict := true) "全射性から入力の存在を得ます。"
  Hint (hidden := true) (strict := true) "入力例　`exact {hf} {y}`"
  exact hf y
  Hint (strict := true) "逆方向：像が全体集合に一致すると仮定します。"
  Hint (hidden := true) (strict := true) "入力例　`intro h`"
  intro h
  Hint (strict := true) "終域の任意の元 y を取ります。"
  Hint (hidden := true) (strict := true) "入力例　`intro y`"
  intro y
  Hint (strict := true) "{y} が終域全体に属することを用意します。"
  Hint (hidden := true) (strict := true) "入力例　`have hy : {y} ∈ (Set.univ : Set {β}) := True.intro`"
  have hy : y ∈ (Set.univ : Set β) := True.intro
  Hint (strict := true) "全体集合を像に書き換えます。"
  Hint (hidden := true) (strict := true) "入力例　`rw [← {h}] at {hy}`"
  rw [← h] at hy
  Hint (strict := true) "像への所属は、出力 {y} を与える入力の存在そのものです。"
  Hint (hidden := true) (strict := true) "入力例　`exact {hy}`"
  exact hy

Conclusion "
### 証明を振り返る
像には出力として実現する値がすべて入ります。終域のどの値にも原像があるという全射性は、像が終域全体になることと同値です。
"
