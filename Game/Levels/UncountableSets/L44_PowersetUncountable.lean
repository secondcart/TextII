import Game.Topics.UncountableSets

open Set
open scoped Topology BigOperators

World "UncountableSets"
Level 44
Title "総仕上げ：自然数の冪集合は非可算"

Introduction "
自然数の部分集合をすべて一列に並べることはできるでしょうか。

第43問のように集合の言葉で対角線を考える方法もあります。ここでは第42問の対応を使って、第8問の結果を直接移してみましょう。
"

/-- 総仕上げ：自然数の冪集合は非可算。 -/
Statement : ¬ Countable (Set ℕ) := by
  Hint "二値列から自然数の冪集合への全単射のうち、単射性だけを第9問の定理で使います。"
  Hint (hidden := true) "入力例　`exact TextII.notCountableOfInj TextII.bitsSetEquiv TextII.bitsSetEquiv.injective TextII.bitSeqNotCountable`"
  exact TextII.notCountableOfInj TextII.bitsSetEquiv TextII.bitsSetEquiv.injective TextII.bitSeqNotCountable

NewTheorem TextII.diagonalSet

Conclusion "
### 証明を振り返る
二値列から自然数の冪集合への全単射は特に単射です。第9問によって二値列の非可算性が移るので、冪集合は非可算です。各部分集合の中で元に番号を振れても、部分集合全体には重複なく番号を振れません。

### 紙で考える課題
自然数 n を一点集合に送る写像が単射であることを示してください。次に第35問と同じ考え方で、今回得た非可算性を使い `TextII.SizeLT ℕ (Set ℕ)` の二条件を確かめましょう。
"
