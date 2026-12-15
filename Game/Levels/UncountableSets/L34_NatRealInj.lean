import Game.Topics.UncountableSets

open Set
open scoped Topology BigOperators

World "UncountableSets"
Level 34
Title "自然数から実数への単射"

Introduction "自然数から実数への単射。仮定とゴールの対応を一つずつ確認しましょう。"

/-- 自然数から実数への単射。 -/
Statement : Function.Injective (fun n : ℕ => (n : ℝ)) := by
  Hint "実数に送った値が等しい二つの自然数を取ります。"
  intro a b h
  Hint "無名関数を適用した等号を型変換の等号に直します。"
  change (a : ℝ) = (b : ℝ) at h
  Hint "実数への型変換を取り除きます。"
  exact_mod_cast h


Conclusion "証明完了。次の問題でも今回の考え方を利用します。"
