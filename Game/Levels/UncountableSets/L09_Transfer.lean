import Game.Topics.UncountableSets

open Set
open scoped Topology BigOperators

World "UncountableSets"
Level 9
Title "非可算性は単射の終域に伝わる"

Introduction "
二値列を区別したまま別の型に移せたら、その型にも番号を振れないと分かるでしょうか。

第19回で、可算な型に単射で入る型は可算だと示しました。その結論が成り立たないとき、終域について何が言えますか。
"

/-- 非可算性は単射の終域に伝わる。 -/
Statement {α β : Type*} (f : α → β) (hf : Function.Injective f) (ha : ¬ Countable α) : ¬ Countable β := by
  Hint "終域が可算だと仮定します。"
  Hint (hidden := true) "入力例　`intro hb`"
  intro hb
  Hint (strict := true) "仮定を型クラスとして利用できるようにします。"
  Hint (hidden := true) (strict := true) "入力例　`letI : Countable {β} := {hb}`"
  letI : Countable β := hb
  Hint "単射による可算性で定義域も可算になり矛盾します。"
  Hint (hidden := true) "入力例　`exact {ha} (TextII.countableOfInj {f} {hf})`"
  exact ha (TextII.countableOfInj f hf)

Conclusion "
### 証明を振り返る
終域に重複のない番号を付けられると、単射を通じて定義域にも重複のない番号が付きます。定義域は非可算なので矛盾します。これで、以後は単射を作ることに集中できます。
"
