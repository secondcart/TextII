import Game.Topics.CountableSets

open Set

World "CountableSets"
Level 12
Title "整数の番号付けは単射"

Introduction "整数の番号付けは単射。各段階で仮定とゴールの対応を確認しましょう。"

/-- 整数の番号付けは単射。 -/
Statement : Function.Injective TextII.intRankZ := by
  Hint "二つの番号が等しいと仮定します。"
  intro a b hab
  Hint "aの符号で分けます。"
  by_cases ha : 0 < a
  Hint "bの符号で分けます。"
  by_cases hb : 0 < b
  Hint "両方正なら一次式を比較します。"
  simp only [TextII.intRankZ, if_pos ha, if_pos hb] at hab
  Hint "整数の一次式の等号から入力の等号を得ます。"
  omega
  Hint "一方が正、他方が非正の場合です。"
  simp only [TextII.intRankZ, if_pos ha, if_neg hb] at hab
  Hint "奇数と偶数の一致は不可能です。"
  omega
  Hint "aが非正の場合についてbの符号を分けます。"
  by_cases hb : 0 < b
  Hint "偶数と奇数の等号になります。"
  simp only [TextII.intRankZ, if_neg ha, if_pos hb] at hab
  Hint "奇偶の矛盾を確認します。"
  omega
  Hint "両方非正の場合は-2倍の等号です。"
  simp only [TextII.intRankZ, if_neg ha, if_neg hb] at hab
  Hint "入力の等号を得ます。"
  omega

NewTheorem TextII.intRankCast

Conclusion "証明完了。ここで確認した内容を次の問題でも利用します。"
