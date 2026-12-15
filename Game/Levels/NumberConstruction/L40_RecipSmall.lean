import Game.Topics.NumberConstruction

open Set

World "NumberConstruction"
Level 40
Title "逆数は任意の正の誤差より小さくなる"

Introduction "逆数は任意の正の誤差より小さくなる。定義と既習の定理を一つずつ使いましょう。"

/-- 逆数は任意の正の誤差より小さくなる。 -/
Statement (ε : ℚ) (hε : 0 < ε) : ∃ N : ℕ, ∀ n : ℕ, N ≤ n → |TextII.recip n| < ε := by
  Hint "有理数のArchimedes性から逆数より大きい自然数を取ります。"
  rcases exists_nat_gt (1 / ε) with ⟨N, hN⟩
  Hint "この N を証人にします。"
  refine ⟨N, ?_⟩
  Hint "十分先の添字を取ります。"
  intro n hn
  Hint "自然数の大小を有理数の大小に移します。"
  have hc : (N : ℚ) ≤ (n : ℚ) := by exact_mod_cast hn
  Hint "分母が正です。"
  have hd : 0 < (n : ℚ) + 1 := by positivity
  Hint "逆数の非負性を示します。"
  have hpos : 0 ≤ TextII.recip n := by unfold TextII.recip; positivity
  Hint "絶対値を外します。"
  rw [abs_of_nonneg hpos]
  Hint "逆数を展開します。"
  unfold TextII.recip
  Hint "正の分母を払います。"
  apply (div_lt_iff₀ hd).mpr
  Hint "Archimedes性で得た不等式も正の分母を払います。"
  have he := (div_lt_iff₀ hε).mp hN
  Hint "積の大小を導きます。"
  nlinarith [mul_nonneg hε.le (show 0 ≤ (n : ℚ) - (N : ℚ) by linarith)]

NewDefinition TextII.recip
NewTheorem TextII.seqMkEq

Conclusion "この問題をクリアしました。次の問題へ進みましょう。"
