import Game.Topics.UncountableSets

open Set
open scoped Topology BigOperators

World "UncountableSets"
Level 30
Title "三進級数による写像は単射"

Introduction "三進級数による写像は単射。仮定とゴールの対応を一つずつ確認しましょう。"

/-- 三進級数による写像は単射。 -/
Statement : Function.Injective TextII.ternary := by
  Hint "二つの列の三進級数の値が等しいと仮定します。"
  intro a b h
  Hint "列の等号を任意の成分の等号に帰着します。"
  funext n
  Hint "数学的帰納法で証明した成分の一致を利用します。"
  exact TextII.digitEq n a b h

NewTheorem TextII.digitEq

Conclusion "証明完了。次の問題でも今回の考え方を利用します。"
