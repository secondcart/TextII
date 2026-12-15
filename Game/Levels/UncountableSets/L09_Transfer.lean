import Game.Topics.UncountableSets

open Set
open scoped Topology BigOperators

World "UncountableSets"
Level 9
Title "非可算性は単射の終域に伝わる"

Introduction "非可算性は単射の終域に伝わる。仮定とゴールの対応を一つずつ確認しましょう。"

/-- 非可算性は単射の終域に伝わる。 -/
Statement {α β : Type*} (f : α → β) (hf : Function.Injective f) (ha : ¬ Countable α) : ¬ Countable β := by
  Hint "終域が可算だと仮定します。"
  intro hb
  Hint "仮定を型クラスとして利用できるようにします。"
  letI : Countable β := hb
  Hint "命題19.2で定義域も可算になり矛盾します。"
  exact ha (TextII.countableOfInj f hf)


Conclusion "証明完了。次の問題でも今回の考え方を利用します。"
