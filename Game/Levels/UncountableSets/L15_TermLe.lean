import Game.Topics.UncountableSets

open Set
open scoped Topology BigOperators

World "UncountableSets"
Level 15
Title "三進級数の各項は重み以下"

Introduction "
どの二値列でも、すべての桁が 1 の列より大きな値は作れません。その事実を一つの桁について証明します。
"

/-- 三進級数の各項は重み以下。 -/
Statement (s : TextII.BitSeq) (n : ℕ) : TextII.bitTerm s n ≤ TextII.weight n := by
  Hint (strict := true) "まず桁の値は 1 以下であることを取り出します。"
  Hint (hidden := true) (strict := true) "入力例　`have hd := (TextII.digitBounds ({s} {n})).2`"
  have hd := (TextII.digitBounds (s n)).2
  Hint (strict := true) "左右に掛ける重みが 0 以上であることを用意します。"
  Hint (hidden := true) (strict := true) "入力例　`have hw := TextII.weightNonneg {n}`"
  have hw := TextII.weightNonneg n
  Hint (strict := true) "非負の重みを左から掛ければ、不等号の向きは変わりません。"
  Hint (hidden := true) (strict := true) "入力例　`have h := mul_le_mul_of_nonneg_left {hd} {hw}`"
  have h := mul_le_mul_of_nonneg_left hd hw
  Hint (strict := true) "右辺に残った 1 との積は、重みそのものです。"
  Hint (hidden := true) (strict := true) "入力例　`rw [mul_one] at {h}`"
  rw [mul_one] at h
  Hint (strict := true) "左辺は第 n 項の定義です。先ほど得た不等式が使えます。"
  Hint (hidden := true) (strict := true) "入力例　`exact {h}`"
  exact h

NewTheorem mul_le_mul_of_nonneg_left mul_one

Conclusion "
### 紙の証明
第 n 桁の値は 1 以下です。重みが非負なので、それを両辺に掛けると第 n 項は重みの 1 倍以下、つまり重み以下になります。
"
