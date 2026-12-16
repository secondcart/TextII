import Game.Topics.UncountableSets

open Set
open scoped Topology BigOperators

World "UncountableSets"
Level 40
Title "列を集合に変換して復元する"

Introduction "
二値列で true になる位置を集めれば自然数の部分集合です。逆に各番号が集合に入るかどうかを並べれば列が復元できます。

ここで示すのは `TextII.setToBits (TextII.bitsToSet s) = s` です。
"

/-- 列を集合に変換して復元する。 -/
Statement (s : TextII.BitSeq) : TextII.setToBits (TextII.bitsToSet s) = s := by
  Hint (strict := true) "列の等号を成分ごとの等号に帰着します。"
  Hint (hidden := true) (strict := true) "入力例　`funext n`"
  funext n
  Hint (strict := true) "第n成分が false または true のそれぞれで、所属を判定した真偽値が元と同じになります。"
  Hint (hidden := true) (strict := true) "入力例　`cases h : {s} {n} <;> simp [TextII.setToBits, TextII.bitsToSet, h]`"
  cases h : s n <;> simp [TextII.setToBits, TextII.bitsToSet, h]

NewDefinition TextII.setToBits
NewTheorem TextII.bitsRoundTrip

Conclusion "
### 証明を振り返る
true の位置を集めた集合に n が入るかどうかを調べると、元の第 n 成分が復元されます。各成分が戻るため列全体が元通りです。
"
