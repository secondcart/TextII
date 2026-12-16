import Game.Topics.NumberConstruction

open Set

World "NumberConstruction"
Level 40
Title "逆数は任意の正の誤差より小さくなる"

Introduction "逆数は任意の正の誤差より小さくなる。定義と既習の定理を一つずつ使いましょう。"

/-- 逆数は任意の正の誤差より小さくなる。 -/
Statement (ε : ℚ) (hε : 0 < ε) : ∃ N : ℕ, ∀ n : ℕ, N ≤ n → |TextII.recip n| < ε := by
  Hint "有理数のArchimedes性から逆数より大きい自然数を取ります。"
  Hint (hidden := true) "入力例：`rcases exists_nat_gt (1 / ε) with ⟨N, hN⟩`。変数名は画面に合わせてください。"
  rcases exists_nat_gt (1 / ε) with ⟨N, hN⟩
  Hint "この N を証人にします。"
  Hint (hidden := true) "入力例：`refine ⟨N, ?_⟩`。変数名は画面に合わせてください。"
  refine ⟨N, ?_⟩
  Hint "十分先の添字を取ります。"
  Hint (hidden := true) "入力例：`intro n hn`。変数名は画面に合わせてください。"
  intro n hn
  Hint (strict := true) "自然数の大小を有理数の大小に移します。"
  Hint (hidden := true) "入力例：`have hc : (N : ℚ) ≤ (n : ℚ) := by exact_mod_cast hn`。変数名は画面に合わせてください。"
  have hc : (N : ℚ) ≤ (n : ℚ) := by exact_mod_cast hn
  Hint (strict := true) "分母が正です。"
  Hint (hidden := true) "入力例：`have hd : 0 < (n : ℚ) + 1 := by positivity`。変数名は画面に合わせてください。"
  have hd : 0 < (n : ℚ) + 1 := by positivity
  Hint (strict := true) "逆数の非負性を示します。"
  Hint (hidden := true) "入力例：`have hpos : 0 ≤ TextII.recip n := by unfold TextII.recip; positivity`。変数名は画面に合わせてください。"
  have hpos : 0 ≤ TextII.recip n := by unfold TextII.recip; positivity
  Hint "絶対値を外します。"
  Hint (hidden := true) "入力例：`rw [abs_of_nonneg hpos]`。変数名は画面に合わせてください。"
  rw [abs_of_nonneg hpos]
  Hint "逆数を展開します。"
  Hint (hidden := true) "入力例：`unfold TextII.recip`。変数名は画面に合わせてください。"
  unfold TextII.recip
  Hint "正の分母を払います。"
  Hint (hidden := true) "入力例：`apply (div_lt_iff₀ hd).mpr`。変数名は画面に合わせてください。"
  apply (div_lt_iff₀ hd).mpr
  Hint (strict := true) "Archimedes性で得た不等式も正の分母を払います。"
  Hint (hidden := true) "入力例：`have he := (div_lt_iff₀ hε).mp hN`。変数名は画面に合わせてください。"
  have he := (div_lt_iff₀ hε).mp hN
  Hint "積の大小を導きます。"
  Hint (hidden := true) "入力例：`nlinarith [mul_nonneg hε.le (show 0 ≤ (n : ℚ) - (N : ℚ) by linarith)]`。変数名は画面に合わせてください。"
  nlinarith [mul_nonneg hε.le (show 0 ≤ (n : ℚ) - (N : ℚ) by linarith)]

NewDefinition TextII.recip
NewTheorem TextII.seqMkEq

Conclusion "この問題をクリアしました。次の問題へ進みましょう。\n\n### 証明の流れとLeanの対応\n1. 仮定を分解し、必要な証人や条件を取り出す。 有理数のArchimedes性から逆数より大きい自然数を取ります。 Lean：`rcases exists_nat_gt (1 / ε) with ⟨N, hN⟩`\n2. 現在のゴールに対応する証明操作を行う。 この N を証人にします。 Lean：`refine ⟨N, ?_⟩`\n3. 仮定を置くか、任意の対象を固定する。 十分先の添字を取ります。 Lean：`intro n hn`\n4. 後で利用する中間結果を証明する。 自然数の大小を有理数の大小に移します。 Lean：`have hc : (N : ℚ) ≤ (n : ℚ) := by exact_mod_cast hn`\n5. 後で利用する中間結果を証明する。 分母が正です。 Lean：`have hd : 0 < (n : ℚ) + 1 := by positivity`\n6. 後で利用する中間結果を証明する。 逆数の非負性を示します。 Lean：`have hpos : 0 ≤ TextII.recip n := by unfold TextII.recip; positivity`\n7. 等式または同値を用いて書き換える。 絶対値を外します。 Lean：`rw [abs_of_nonneg hpos]`\n8. 定義を展開する。 逆数を展開します。 Lean：`unfold TextII.recip`\n9. 結論を導く定理の前提を新たな目標とする。 正の分母を払います。 Lean：`apply (div_lt_iff₀ hd).mpr`\n10. 後で利用する中間結果を証明する。 Archimedes性で得た不等式も正の分母を払います。 Lean：`have he := (div_lt_iff₀ hε).mp hN`\n11. 多項式の等式・不等式から結論を導く。 積の大小を導きます。 Lean：`nlinarith [mul_nonneg hε.le (show 0 ≤ (n : ℚ) - (N : ℚ) by linarith)]`"
