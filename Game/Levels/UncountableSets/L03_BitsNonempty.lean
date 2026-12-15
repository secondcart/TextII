import Game.Topics.UncountableSets

open Set
open scoped Topology BigOperators

World "UncountableSets"
Level 3
Title "0–1無限列全体は空でない"

Introduction "0–1無限列全体は空でない。仮定とゴールの対応を一つずつ確認しましょう。"

/-- 0–1無限列全体は空でない。 -/
Statement : Nonempty TextII.BitSeq := by
  Hint "すべての成分が0の列を証人に選びます。"
  exact ⟨TextII.zeroSeq⟩

NewDefinition TextII.BitSeq

Conclusion "証明完了。次の問題でも今回の考え方を利用します。"
