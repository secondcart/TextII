import Game.Topics.CountableSets

open Set

World "CountableSets"
Level 24
Title "等しい番号なら同じ対角線"

Introduction "等しい番号なら同じ対角線。各段階で仮定とゴールの対応を確認しましょう。"

/-- 等しい番号なら同じ対角線。 -/
Statement (a b c d : ℕ) (h : TextII.diagCode (a, b) = TextII.diagCode (c, d)) : a + b = c + d := by
  Hint "対角線の和が異なると仮定します。"
  by_contra hn
  Hint "最初の対角線が小さいかで分けます。"
  by_cases hl : a + b < c + d
  Hint "番号が真に小さくなります。"
  have ht := TextII.diagSeparated a b c d hl
  Hint "番号の等号と矛盾します。"
  omega
  Hint "等しくも小さくもなければ逆向きに小さいです。"
  have hg : c + d < a + b := by omega
  Hint "逆向きの番号の狭義不等式を得ます。"
  have ht := TextII.diagSeparated c d a b hg
  Hint "番号の等号と矛盾します。"
  omega

NewTheorem TextII.diagSeparated

Conclusion "証明完了。ここで確認した内容を次の問題でも利用します。"
