import Game.Topics.BasicExercises

open Set

World "BasicExercises"
Level 39
Title "演習28.11-E：符号反転は通常の順序を保たない"

Introduction "特定の加法同型が順序を保たないことを示します。整数が自身と順序同型でないという主張ではありません。"

/-- 演習28.11-E：符号反転は通常の順序を保たない。 -/
Statement : ¬ Monotone (fun n : ℤ => -n) := by
  Hint "順序保存を仮定します。"
  intro h
  Hint "0と1の大小関係を用意します。"
  have h01 : (0 : ℤ) ≤ 1 := by norm_num
  Hint "仮定の単調性を利用します。"
  have he := h h01
  Hint "無名関数を展開して具体的な不等式にします。"
  change -(0 : ℤ) ≤ -1 at he
  Hint "0が−1以下であることは矛盾です。"
  norm_num at he

NewTheorem TextII.negAddIso TextII.negNotMonotone

Conclusion "この問題をクリアしました。基本演習の全範囲を終えました。"
