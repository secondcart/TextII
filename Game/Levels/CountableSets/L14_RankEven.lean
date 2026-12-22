import Game.Topics.CountableSets

open Set

World "CountableSets"
Level 14
Title "偶数番号の原像"

Introduction "
偶数番号 k を受け取ったとき、どの整数に戻るかを確かめます。`k / 2` は自然数の商です。負号を付ける前に整数へ移すのはなぜでしょうか。
"

/-- 偶数番号の原像。 -/
Statement (k : ℕ) (hk : k % 2 = 0) : TextII.intRank (-((k / 2 : ℕ) : ℤ)) = k := by
  Hint (strict := true) "商は非負なのでその負数は非正です。"
  Hint (hidden := true) (strict := true) "入力例　`have hz : ¬ 0 < -(({k} / 2 : ℕ) : ℤ) := by omega`"
  have hz : ¬ 0 < -((k / 2 : ℕ) : ℤ) := by omega
  Hint (strict := true) "整数への変換の等式を得ます。"
  Hint (hidden := true) (strict := true) "入力例　`have h := TextII.intRankCast (-(({k} / 2 : ℕ) : ℤ))`"
  have h := TextII.intRankCast (-((k / 2 : ℕ) : ℤ))
  Hint "非正整数の番号は-2倍です。"
  Hint (hidden := true) "入力例　`rw [TextII.intRankZ, ite_eq_right {hz}] at {h}`"
  rw [TextII.intRankZ, ite_eq_right hz] at h
  Hint "余り0の条件から番号がkになることを示します。"
  Hint (hidden := true) "入力例　`omega`"
  omega

NewTheorem TextII.intRankInj

Conclusion "
### 証明を振り返る
商を q とすると、余りが 0 なので k は 2q です。整数 −q は 0 以下で、その番号は −2 × (−q) です。したがって元の k に戻ります。k が 0 の場合もこの計算に含まれます。
"
