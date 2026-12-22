import Game.Topics.CountableSets

open Set

World "CountableSets"
Level 15
Title "奇数番号の原像"

Introduction "
第14問と違って、今度の番号には 2 で割ると余りがあります。商に 1 を足した正の整数を番号の式へ戻してみましょう。
"

/-- 奇数番号の原像。 -/
Statement (k : ℕ) (hk : k % 2 ≠ 0) : TextII.intRank (((k / 2 : ℕ) : ℤ) + 1) = k := by
  Hint (strict := true) "商に1を加えると正です。"
  Hint (hidden := true) (strict := true) "入力例　`have hz : 0 < (({k} / 2 : ℕ) : ℤ) + 1 := by omega`"
  have hz : 0 < ((k / 2 : ℕ) : ℤ) + 1 := by omega
  Hint (strict := true) "整数への変換の等式を得ます。"
  Hint (hidden := true) (strict := true) "入力例　`have h := TextII.intRankCast ((({k} / 2 : ℕ) : ℤ) + 1)`"
  have h := TextII.intRankCast (((k / 2 : ℕ) : ℤ) + 1)
  Hint "正整数の番号は2倍して1を引いた値です。"
  Hint (hidden := true) "入力例　`rw [TextII.intRankZ, ite_eq_left {hz}] at {h}`"
  rw [TextII.intRankZ, ite_eq_left hz] at h
  Hint "余りが1なので番号はkに一致します。"
  Hint (hidden := true) "入力例　`omega`"
  omega

NewTheorem TextII.intRankEven

Conclusion "
### 証明を振り返る
商を q とすると k は 2q + 1 です。q + 1 は正なので、番号は 2(q + 1) − 1 となり、ちょうど k に一致します。
"
