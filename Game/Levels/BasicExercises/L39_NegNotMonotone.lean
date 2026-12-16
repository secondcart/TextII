import Game.Topics.BasicExercises

open Set

World "BasicExercises"
Level 39
Title "符号反転は通常の順序を保たない"

Introduction "
特定の加法同型が順序を保たないことを示します。整数が自身と順序同型でないという主張ではありません。
"

/-- 符号反転は通常の順序を保たない。 -/
Statement : ¬ Monotone (fun n : ℤ => -n) := by
  Hint (strict := true) "順序保存を仮定します。"
  Hint (hidden := true) (strict := true) "入力例　`intro h`"
  intro h
  Hint (strict := true) "0と1の大小関係を用意します。途中で使う `0 ≤ 1` を先に示しましょう。"
  Hint (hidden := true) (strict := true) "入力例　`have h01 : (0 : ℤ) ≤ 1 := by norm_num`"
  have h01 : (0 : ℤ) ≤ 1 := by norm_num
  Hint (strict := true) "仮定の単調性を利用します。途中で使う `(fun n => -n) 0 ≤ (fun n => -n) 1` を先に示しましょう。"
  Hint (hidden := true) (strict := true) "入力例　`have he := {h} {h01}`"
  have he := h h01
  Hint (strict := true) "0が−1以下であることは矛盾です。"
  Hint (hidden := true) (strict := true) "入力例　`norm_num at {he}`"
  norm_num at he

NewTheorem TextII.negAddIso TextII.negNotMonotone

Conclusion "
### 紙の証明
0 ≤ 1 である。もし符号反転が順序を保てば 0 ≤ −1 が従うが、これは成り立たない。全単射であり加法を保つという二つの性質から、順序の保存までは導けない。
"
