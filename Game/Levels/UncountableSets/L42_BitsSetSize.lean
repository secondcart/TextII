import Game.Topics.UncountableSets

open Set
open scoped Topology BigOperators

World "UncountableSets"
Level 42
Title "0–1無限列と冪集合の濃度は等しい"

Introduction "
二値列で true になる位置を集めれば自然数の部分集合です。逆に各番号が集合に入るかどうかを並べれば列が復元できます。

ここで示すのは `TextII.SameSize TextII.BitSeq (Set ℕ)` です。
"

/-- 0–1無限列と冪集合の濃度は等しい。 -/
Statement : TextII.SameSize TextII.BitSeq (Set ℕ) := by
  Hint (strict := true) "二つの逆写像条件から作った Equiv を証人にします。"
  Hint (hidden := true) (strict := true) "入力例　`exact ⟨TextII.bitsSetEquiv⟩`"
  exact ⟨TextII.bitsSetEquiv⟩

NewDefinition TextII.bitsSetEquiv

Conclusion "
### 証明を振り返る
列と集合の変換は、どちらから始めても元に戻ります。したがって二値無限列の全体と自然数の冪集合は等濃です。
"
