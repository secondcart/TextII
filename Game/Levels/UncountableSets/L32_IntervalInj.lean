import Game.Topics.UncountableSets

open Set
open scoped Topology BigOperators

World "UncountableSets"
Level 32
Title "閉区間への写像も単射"

Introduction "閉区間への写像も単射。仮定とゴールの対応を一つずつ確認しましょう。"

/-- 閉区間への写像も単射。 -/
Statement : Function.Injective TextII.ternaryInterval := by
  Hint "閉区間の元として出力が一致する二つの列を取ります。"
  intro a b h
  Hint "閉区間から実数への値の写像を等号の両辺に適用します。"
  have heq : TextII.ternary a = TextII.ternary b := congrArg (fun x : ↥(Set.Icc (0 : ℝ) 1) => x.val) h
  Hint "三進級数の単射性を利用します。"
  exact TextII.ternaryInj heq

NewDefinition TextII.ternaryInterval

Conclusion "証明完了。次の問題でも今回の考え方を利用します。"
