import Game.Topics.CompositionQuotients

World "CompositionQuotients"
Level 10
Title "中間集合の反例：最後は非単射"

Introduction "
第9問で使われなかった中間の元にも、後の写像は定義されています。`TextII.twoToOne` が区別できない二つの入力を見つけられますか。
"

/-- 中間集合の反例：最後は非単射。 -/
Statement : ¬ Function.Injective TextII.twoToOne := by
  Hint "単射と仮定します。"
  Hint (hidden := true) "入力例　`intro h`"
  intro h
  Hint (strict := true) "出力を比べたとき、どの異なる二つの入力から同じ値が得られるでしょうか。"
  Hint (hidden := true) (strict := true) "入力例　`have heq : TextII.twoToOne false = TextII.twoToOne true := rfl`"
  have heq : TextII.twoToOne false = TextII.twoToOne true := rfl
  Hint (strict := true) "その等号に {h} を使うと、入力についてどんな等号になりますか。"
  Hint (hidden := true) (strict := true) "入力例　`have hbad : false = true := {h} {heq}`"
  have hbad : false = true := h heq
  Hint "矛盾する等号から目標を閉じます。"
  Hint (hidden := true) "入力例　`cases {hbad}`"
  cases hbad

NewTheorem TextII.oneToTwoNotSurjective

Conclusion "
### 証明を振り返る
二つ目の写像は `false` と `true` を同じ値に送ります。合成の途中では一方しか使わないため、この衝突は合成の単射性を妨げません。

### 紙で考える課題

一元集合 {1} から {a, b} への写像 f と、そこから {1} への写像 g を矢印で描きましょう。合成は全単射なのに、f と g はそれぞれどの性質を満たさないでしょうか。一般に合成が全単射のとき、「f が全射」と「g が単射」が同値になることも示してください。
"
