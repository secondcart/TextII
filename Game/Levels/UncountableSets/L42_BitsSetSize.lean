import Game.Topics.UncountableSets

open Set
open scoped Topology BigOperators

World "UncountableSets"
Level 42
Title "二値列全体と自然数の冪集合の濃度は等しい"

Introduction "
第40・41問で両方向の往復が元に戻ると分かりました。これは濃度について何を意味しますか。

`Set ℕ` の元は自然数の部分集合です。二つの写像と往復の証明が `TextII.bitsSetEquiv` にまとまっています。
"

/-- 二値列全体と自然数の冪集合の濃度は等しい。 -/
Statement : TextII.SameSize TextII.BitSeq (Set ℕ) := by
  Hint "二つの逆写像条件から作った `Equiv` を証人にします。"
  Hint (hidden := true) "入力例　`exact ⟨TextII.bitsSetEquiv⟩`"
  exact ⟨TextII.bitsSetEquiv⟩

NewDefinition TextII.bitsSetEquiv

NewTheorem TextII.setRoundTrip

Conclusion "
### 証明を振り返る
二値列と自然数の部分集合を互いに復元できるので、両者の間には全単射があります。したがって二値列全体と自然数の冪集合の濃度は等しくなります。
"
