import Game.Doc.Support
import Game.Topics.NumberConstruction

open Set

World "NumberConstruction"
Level 40
Title "逆数は任意の正の誤差より小さくなる"

Introduction "
1/(n + 1) を正の誤差 ε より小さくするには、分母をどれだけ大きくすればよいでしょうか。

`TextII.recip n` の分母の `↑n` は自然数を有理数に移した値です。`show P by …` は途中で示す命題を P と指定する書き方です。
"

/-- 逆数は任意の正の誤差より小さくなる。 -/
Statement (ε : ℚ) (hε : 0 < ε) : ∃ N : ℕ, ∀ n : ℕ, N ≤ n → |TextII.recip n| < ε := by
  Hint (strict := true) "`exists_nat_gt` で、誤差の逆数を超える自然数があることを使います。"
  Hint (hidden := true) (strict := true) "入力例　`rcases exists_nat_gt (1 / {ε}) with ⟨N, hN⟩`"
  rcases exists_nat_gt (1 / ε) with ⟨N, hN⟩
  Hint "得られた自然数を、評価を始める番号にします。"
  Hint (hidden := true) "入力例　`refine ⟨{N}, ?_⟩`"
  refine ⟨N, ?_⟩
  Hint "それ以降の任意の番号と、下限を表す仮定を取ります。"
  Hint (hidden := true) "入力例　`intro n hn`"
  intro n hn
  Hint (strict := true) "下限の不等式を `exact_mod_cast` で有理数の大小に移します。"
  Hint (hidden := true) (strict := true) "入力例　`have hc : ({N} : ℚ) ≤ ({n} : ℚ) := by exact_mod_cast {hn}`"
  have hc : (N : ℚ) ≤ (n : ℚ) := by exact_mod_cast hn
  Hint (strict := true) "分母を払う前に、自然数に 1 を足した分母の正値性を示します。"
  Hint (hidden := true) (strict := true) "入力例　`have hd : 0 < ({n} : ℚ) + 1 := by positivity`"
  have hd : 0 < (n : ℚ) + 1 := by positivity
  Hint (strict := true) "逆数の絶対値を外すために `TextII.recip` の非負性を用意します。"
  Hint (hidden := true) (strict := true) "入力例　`have hpos : 0 ≤ TextII.recip {n} := by unfold TextII.recip; positivity`"
  have hpos : 0 ≤ TextII.recip n := by unfold TextII.recip; positivity
  Hint "`abs_of_nonneg` を非負性の証明とともに使います。"
  Hint (hidden := true) "入力例　`rw [abs_of_nonneg {hpos}]`"
  rw [abs_of_nonneg hpos]
  Hint "`TextII.recip` を分数に戻し、分母を見える形にします。"
  Hint (hidden := true) "入力例　`unfold TextII.recip`"
  unfold TextII.recip
  Hint "`div_lt_iff₀` の逆向きで、正の分母を両辺に掛けた目標に移ります。"
  Hint (hidden := true) "入力例　`apply (div_lt_iff₀ {hd}).mpr`"
  apply (div_lt_iff₀ hd).mpr
  Hint (strict := true) "開始番号を決めた仮定にも `div_lt_iff₀` を順向きに使い、誤差を掛けます。"
  Hint (hidden := true) (strict := true) "入力例　`have he := (div_lt_iff₀ {hε}).mp {hN}`"
  have he := (div_lt_iff₀ hε).mp hN
  Hint "開始番号から先へ進んだ分と正の誤差との積が非負であることを添えて計算します。"
  Hint (hidden := true) "入力例　`nlinarith [mul_nonneg {hε}.le (show 0 ≤ ({n} : ℚ) - ({N} : ℚ) by linarith)]`"
  nlinarith [mul_nonneg hε.le (show 0 ≤ (n : ℚ) - (N : ℚ) by linarith)]

NewDefinition TextII.recip
NewTheorem TextII.seqMkEq abs_of_nonneg
NewTactic «show»

Conclusion "
### 証明を振り返る
Archimedes 性から 1/ε より大きい自然数 N を取れます。n ≥ N なら n + 1 > 1/ε なので、0 < 1/(n + 1) < ε です。分母に 1 を加えることで n = 0 の項も定義できます。
"
