import Game.Doc.Support
import Game.Topics.NumberConstruction

open Set

World "NumberConstruction"
Level 40
Title "逆数は任意の正の誤差より小さくなる"

Introduction "
数列の初めの数項が違っていても、同じ番号の項の差が 0 に近づけば、ここで作る商型では同じ実数を表します。

途中で `↑N ≤ ↑n` が分かると、どの条件に使えるでしょうか。
"

/-- 逆数は任意の正の誤差より小さくなる。 -/
Statement (ε : ℚ) (hε : 0 < ε) : ∃ N : ℕ, ∀ n : ℕ, N ≤ n → |TextII.recip n| < ε := by
  Hint (strict := true) "有理数のArchimedes性から逆数より大きい自然数を取ります。"
  Hint (hidden := true) (strict := true) "入力例　`rcases exists_nat_gt (1 / {ε}) with ⟨N, hN⟩`"
  rcases exists_nat_gt (1 / ε) with ⟨N, hN⟩
  Hint (strict := true) "この {N} を証人にします。"
  Hint (hidden := true) (strict := true) "入力例　`refine ⟨{N}, ?_⟩`"
  refine ⟨N, ?_⟩
  Hint (strict := true) "十分先の添字を取ります。"
  Hint (hidden := true) (strict := true) "入力例　`intro n hn`"
  intro n hn
  Hint (strict := true) "自然数の大小を有理数の大小に移します。途中で使う `↑{N} ≤ ↑{n}` を先に示しましょう。"
  Hint (hidden := true) (strict := true) "入力例　`have hc : ({N} : ℚ) ≤ ({n} : ℚ) := by exact_mod_cast {hn}`"
  have hc : (N : ℚ) ≤ (n : ℚ) := by exact_mod_cast hn
  Hint (strict := true) "途中で使う `0 < ↑{n} + 1` を先に示しましょう。"
  Hint (hidden := true) (strict := true) "入力例　`have hd : 0 < ({n} : ℚ) + 1 := by positivity`"
  have hd : 0 < (n : ℚ) + 1 := by positivity
  Hint (strict := true) "逆数の非負性を示します。途中で使う `0 ≤ TextII.recip {n}` を先に示しましょう。"
  Hint (hidden := true) (strict := true) "入力例　`have hpos : 0 ≤ TextII.recip {n} := by unfold TextII.recip; positivity`"
  have hpos : 0 ≤ TextII.recip n := by unfold TextII.recip; positivity
  Hint (strict := true) "絶対値を外します。"
  Hint (hidden := true) (strict := true) "入力例　`rw [abs_of_nonneg {hpos}]`"
  rw [abs_of_nonneg hpos]
  Hint (strict := true) "逆数を展開します。"
  Hint (hidden := true) (strict := true) "入力例　`unfold TextII.recip`"
  unfold TextII.recip
  Hint (strict := true) "正の分母を払います。"
  Hint (hidden := true) (strict := true) "入力例　`apply (div_lt_iff₀ {hd}).mpr`"
  apply (div_lt_iff₀ hd).mpr
  Hint (strict := true) "Archimedes性で得た不等式も正の分母を払います。"
  Hint (hidden := true) (strict := true) "入力例　`have he := (div_lt_iff₀ {hε}).mp {hN}`"
  have he := (div_lt_iff₀ hε).mp hN
  Hint (strict := true) "積の大小を導きます。"
  Hint (hidden := true) (strict := true) "入力例　`nlinarith [mul_nonneg {hε}.le (show 0 ≤ ({n} : ℚ) - ({N} : ℚ) by linarith)]`"
  nlinarith [mul_nonneg hε.le (show 0 ≤ (n : ℚ) - (N : ℚ) by linarith)]

NewDefinition TextII.recip
NewTheorem TextII.seqMkEq abs_of_nonneg
NewTactic «show»

Conclusion "
### 証明を振り返る
正の誤差の逆数を超える自然数を選ぶと、それ以後の n について 1/(n + 1) は指定した誤差より小さくなります。
"
