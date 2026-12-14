import Game.Topics.CountableSets

open Set

World "CountableSets"
Level 9
Title "整数の番号は非負"

Introduction "整数の番号は非負。各段階で仮定とゴールの対応を確認しましょう。"

/-- 整数の番号は非負。 -/
Statement (z : ℤ) : 0 ≤ TextII.intRankZ z := by
  Hint "正か非正かで分けます。"
  by_cases hz : 0 < z
  Hint "番号付けの定義を展開します。"
  unfold TextII.intRankZ
  Hint "正の場合は2z-1です。"
  rw [if_pos hz]
  Hint "正の整数は1以上です。"
  omega
  Hint "非正の場合も定義を展開します。"
  unfold TextII.intRankZ
  Hint "非正の場合は-2zです。"
  rw [if_neg hz]
  Hint "非正の整数の符号を変えると非負です。"
  omega

NewDefinition TextII.intRankZ
NewTheorem TextII.countableIffFiniteOrCountablyInfinite

Conclusion "証明完了。ここで確認した内容を次の問題でも利用します。"
