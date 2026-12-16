import Game.Topics.CountableSets

open Set

World "CountableSets"
Level 40
Title "正の有理数への分数写像は全射"

Introduction "正の有理数への分数写像は全射。各段階で仮定とゴールの対応を確認しましょう。"

/-- 正の有理数への分数写像は全射。 -/
Statement : Function.Surjective TextII.posFraction := by
  Hint "任意の正の有理数を取ります。"
  Hint (hidden := true) "入力例：`intro r`。変数名は画面に合わせてください。"
  intro r
  Hint (strict := true) "分子の正値性を利用します。"
  Hint (hidden := true) "入力例：`have hn := TextII.posRatNumPos r`。変数名は画面に合わせてください。"
  have hn := TextII.posRatNumPos r
  Hint (strict := true) "分子を自然数に変換しても正です。"
  Hint (hidden := true) "入力例：`have hp : 0 < r.val.num.toNat := by omega`。変数名は画面に合わせてください。"
  have hp : 0 < r.val.num.toNat := by omega
  Hint "分子と分母の組を証人に選びます。"
  Hint (hidden := true) "入力例：`refine ⟨(⟨r.val.num.toNat, hp⟩, ⟨r.val.den, r.val.den_pos⟩), ?_⟩`。変数名は画面に合わせてください。"
  refine ⟨(⟨r.val.num.toNat, hp⟩, ⟨r.val.den, r.val.den_pos⟩), ?_⟩
  Hint "正の有理数の等号を値の等号に帰着します。"
  Hint (hidden := true) "入力例：`apply Subtype.ext`。変数名は画面に合わせてください。"
  apply Subtype.ext
  Hint "分数写像の定義を展開します。"
  Hint (hidden := true) "入力例：`change (r.val.num.toNat : ℚ) / (r.val.den : ℚ) = r.val`。変数名は画面に合わせてください。"
  change (r.val.num.toNat : ℚ) / (r.val.den : ℚ) = r.val
  Hint (strict := true) "自然数から整数に戻しても元の分子です。"
  Hint (hidden := true) "入力例：`have hc : (r.val.num.toNat : ℤ) = r.val.num := Int.toNat_of_nonneg (le_of_lt hn)`。変数名は画面に合わせてください。"
  have hc : (r.val.num.toNat : ℤ) = r.val.num := Int.toNat_of_nonneg (le_of_lt hn)
  Hint (strict := true) "有理数に変換しても値は同じです。"
  Hint (hidden := true) "入力例：`have hcq : (r.val.num.toNat : ℚ) = (r.val.num : ℚ) := by exact_mod_cast hc`。変数名は画面に合わせてください。"
  have hcq : (r.val.num.toNat : ℚ) = (r.val.num : ℚ) := by exact_mod_cast hc
  Hint "分子を元の整数の値に置き換えます。"
  Hint (hidden := true) "入力例：`rw [hcq]`。変数名は画面に合わせてください。"
  rw [hcq]
  Hint "分子と分母から元の有理数が得られます。"
  Hint (hidden := true) "入力例：`exact Rat.num_div_den r.val`。変数名は画面に合わせてください。"
  exact Rat.num_div_den r.val

NewDefinition TextII.posFraction
NewTheorem TextII.posRatNumPos

Conclusion "証明完了。ここで確認した内容を次の問題でも利用します。\n\n### 証明の流れとLeanの対応\n1. 仮定を置くか、任意の対象を固定する。 任意の正の有理数を取ります。 Lean：`intro r`\n2. 後で利用する中間結果を証明する。 分子の正値性を利用します。 Lean：`have hn := TextII.posRatNumPos r`\n3. 後で利用する中間結果を証明する。 分子を自然数に変換しても正です。 Lean：`have hp : 0 < r.val.num.toNat := by omega`\n4. 現在のゴールに対応する証明操作を行う。 分子と分母の組を証人に選びます。 Lean：`refine ⟨(⟨r.val.num.toNat, hp⟩, ⟨r.val.den, r.val.den_pos⟩), ?_⟩`\n5. 結論を導く定理の前提を新たな目標とする。 正の有理数の等号を値の等号に帰着します。 Lean：`apply Subtype.ext`\n6. 定義上等しい具体的な式に読み替える。 分数写像の定義を展開します。 Lean：`change (r.val.num.toNat : ℚ) / (r.val.den : ℚ) = r.val`\n7. 後で利用する中間結果を証明する。 自然数から整数に戻しても元の分子です。 Lean：`have hc : (r.val.num.toNat : ℤ) = r.val.num := Int.toNat_of_nonneg (le_of_lt hn)`\n8. 後で利用する中間結果を証明する。 有理数に変換しても値は同じです。 Lean：`have hcq : (r.val.num.toNat : ℚ) = (r.val.num : ℚ) := by exact_mod_cast hc`\n9. 等式または同値を用いて書き換える。 分子を元の整数の値に置き換えます。 Lean：`rw [hcq]`\n10. 得られた証明を現在の結論に適用する。 分子と分母から元の有理数が得られます。 Lean：`exact Rat.num_div_den r.val`"
