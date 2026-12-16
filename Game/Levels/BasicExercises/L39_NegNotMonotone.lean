import Game.Topics.BasicExercises

open Set

World "BasicExercises"
Level 39
Title "演習28.11-E：符号反転は通常の順序を保たない"

Introduction "特定の加法同型が順序を保たないことを示します。整数が自身と順序同型でないという主張ではありません。"

/-- 演習28.11-E：符号反転は通常の順序を保たない。 -/
Statement : ¬ Monotone (fun n : ℤ => -n) := by
  Hint "順序保存を仮定します。"
  Hint (hidden := true) "入力例：`intro h`。変数名は画面に合わせてください。"
  intro h
  Hint (strict := true) "0と1の大小関係を用意します。"
  Hint (hidden := true) "入力例：`have h01 : (0 : ℤ) ≤ 1 := by norm_num`。変数名は画面に合わせてください。"
  have h01 : (0 : ℤ) ≤ 1 := by norm_num
  Hint (strict := true) "仮定の単調性を利用します。"
  Hint (hidden := true) "入力例：`have he := h h01`。変数名は画面に合わせてください。"
  have he := h h01
  Hint "無名関数を展開して具体的な不等式にします。"
  Hint (hidden := true) "入力例：`change -(0 : ℤ) ≤ -1 at he`。変数名は画面に合わせてください。"
  change -(0 : ℤ) ≤ -1 at he
  Hint "0が−1以下であることは矛盾です。"
  Hint (hidden := true) "入力例：`norm_num at he`。変数名は画面に合わせてください。"
  norm_num at he

NewTheorem TextII.negAddIso TextII.negNotMonotone

Conclusion "この問題をクリアしました。基本演習の全範囲を終えました。\n\n### 証明の流れとLeanの対応\n1. 仮定を置くか、任意の対象を固定する。 順序保存を仮定します。 Lean：`intro h`\n2. 後で利用する中間結果を証明する。 0と1の大小関係を用意します。 Lean：`have h01 : (0 : ℤ) ≤ 1 := by norm_num`\n3. 後で利用する中間結果を証明する。 仮定の単調性を利用します。 Lean：`have he := h h01`\n4. 定義上等しい具体的な式に読み替える。 無名関数を展開して具体的な不等式にします。 Lean：`change -(0 : ℤ) ≤ -1 at he`\n5. 具体的な数値を計算する。 0が−1以下であることは矛盾です。 Lean：`norm_num at he`"
