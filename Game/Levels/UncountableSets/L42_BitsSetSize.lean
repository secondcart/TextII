import Game.Topics.UncountableSets

open Set
open scoped Topology BigOperators

World "UncountableSets"
Level 42
Title "0–1無限列と冪集合の濃度は等しい"

Introduction "0–1無限列と冪集合の濃度は等しい。仮定とゴールの対応を一つずつ確認しましょう。"

/-- 0–1無限列と冪集合の濃度は等しい。 -/
Statement : TextII.SameSize TextII.BitSeq (Set ℕ) := by
  Hint "二つの逆写像条件から作った Equiv を証人にします。"
  exact ⟨TextII.bitsSetEquiv⟩

NewDefinition TextII.bitsSetEquiv

Conclusion "証明完了。次の問題でも今回の考え方を利用します。"
