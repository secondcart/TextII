import Game.Topics.UncountableSets

open Set
open scoped Topology BigOperators

World "UncountableSets"
Level 9
Title "非可算性は単射の終域に伝わる"

Introduction "
可算な集合に単射で入る集合も可算です。ここではその対偶を使い、非可算性をより大きい集合に移します。

否定の中身を仮定したとき、どの事実と両立しなくなるかを探してください。
"

/-- 非可算性は単射の終域に伝わる。 -/
Statement {α β : Type*} (f : α → β) (hf : Function.Injective f) (ha : ¬ Countable α) : ¬ Countable β := by
  Hint (strict := true) "終域が可算だと仮定します。"
  Hint (hidden := true) (strict := true) "入力例　`intro hb`"
  intro hb
  Hint (strict := true) "仮定を型クラスとして利用できるようにします。"
  Hint (hidden := true) (strict := true) "入力例　`letI : Countable {β} := {hb}`"
  letI : Countable β := hb
  Hint (strict := true) "単射による可算性で定義域も可算になり矛盾します。"
  Hint (hidden := true) (strict := true) "入力例　`exact {ha} (TextII.countableOfInj {f} {hf})`"
  exact ha (TextII.countableOfInj f hf)

Conclusion "
### 証明を振り返る
終域に自然数の番号を付けられるなら、単射を通して定義域にも重複のない番号が付きます。定義域が非可算なら、終域も非可算です。
"
