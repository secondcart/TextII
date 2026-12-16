import Game.Topics.NumberConstruction

open Set

World "NumberConstruction"
Level 38
Title "Cauchy列の関係：推移性"

Introduction "
Cauchy 列では、十分先の任意の二項の距離をいくらでも小さくできます。二列の同値性では、同じ番号の二項を比較します。二つの誤差を足すときは先に許容幅を分けておきます。

途中で `0 < ε / 2` が分かると、どの条件に使えるでしょうか。
"

/-- Cauchy列の関係：推移性。 -/
Statement (q r s : TextII.CauchySeq) (hqr : TextII.seqRel q r) (hrs : TextII.seqRel r s) : TextII.seqRel q s := by
  Hint (strict := true) "正の誤差を取ります。"
  Hint (hidden := true) (strict := true) "入力例　`intro ε hε`"
  intro ε hε
  Hint (strict := true) "途中で使う `0 < {ε} / 2` を先に示しましょう。"
  Hint (hidden := true) (strict := true) "入力例　`have hh : 0 < {ε} / 2 := by linarith`"
  have hh : 0 < ε / 2 := by linarith
  Hint (strict := true) "第一の同値性を半分の誤差で使います。"
  Hint (hidden := true) (strict := true) "入力例　`rcases {hqr} ({ε} / 2) {hh} with ⟨N₁, h₁⟩`"
  rcases hqr (ε / 2) hh with ⟨N₁, h₁⟩
  Hint (strict := true) "第二の同値性も同様に使います。"
  Hint (hidden := true) (strict := true) "入力例　`rcases {hrs} ({ε} / 2) {hh} with ⟨N₂, h₂⟩`"
  rcases hrs (ε / 2) hh with ⟨N₂, h₂⟩
  Hint (strict := true) "両方を満たす最大の添字を選びます。"
  Hint (hidden := true) (strict := true) "入力例　`refine ⟨max {N₁} {N₂}, ?_⟩`"
  refine ⟨max N₁ N₂, ?_⟩
  Hint (strict := true) "含意の前提を仮定に移し、結論を目標に残します。"
  Hint (hidden := true) (strict := true) "入力例　`intro n hn`"
  intro n hn
  Hint (strict := true) "第一の評価を得ます。途中で使う `|↑{q} {n} - ↑{r} {n}| < {ε} / 2` を先に示しましょう。"
  Hint (hidden := true) (strict := true) "入力例　`have ha := {h₁} {n} (le_trans (le_max_left {N₁} {N₂}) {hn})`"
  have ha := h₁ n (le_trans (le_max_left N₁ N₂) hn)
  Hint (strict := true) "第二の評価を得ます。途中で使う `|↑{r} {n} - ↑{s} {n}| < {ε} / 2` を先に示しましょう。"
  Hint (hidden := true) (strict := true) "入力例　`have hb := {h₂} {n} (le_trans (le_max_right {N₁} {N₂}) {hn})`"
  have hb := h₂ n (le_trans (le_max_right N₁ N₂) hn)
  Hint (strict := true) "目標は `|↑{q} {n} - ↑{s} {n}| < {ε}` です。二つの誤差を足します。"
  Hint (hidden := true) (strict := true) "入力例　`exact TextII.halfErrorBound ({q}.val {n}) ({r}.val {n}) ({s}.val {n}) {ε} {ha} {hb}`"
  exact TextII.halfErrorBound (q.val n) (r.val n) (s.val n) ε ha hb

NewTheorem TextII.halfErrorBound

Conclusion "
### 証明を振り返る
二組の列にそれぞれ誤差 ε/2 を指定し、二つの境界の大きいほうから先を見ます。両方の評価が同時に使え、三角不等式で推移性が従います。
"
