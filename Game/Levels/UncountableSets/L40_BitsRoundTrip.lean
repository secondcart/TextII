import Game.Topics.UncountableSets

open Set
open scoped Topology BigOperators

World "UncountableSets"
Level 40
Title "列を集合に変換して復元する"

Introduction "
第39問でメモした集合から、元の列を復元できるでしょうか。

`TextII.setToBits S` は位置 n で `n ∈ S` を判定し、真なら `true` を返します。元の成分が 0 のところも戻るか確かめましょう。
"

/-- 列を集合に変換して復元する。 -/
Statement (s : TextII.BitSeq) : TextII.setToBits (TextII.bitsToSet s) = s := by
  Hint "列の等号を成分ごとの等号に帰着します。"
  Hint (hidden := true) "入力例　`funext n`"
  funext n
  Hint "第 n 成分が `false` または `true` のそれぞれで、所属を判定した真偽値が元と同じになります。"
  Hint (hidden := true) "入力例　`cases h : {s} {n} <;> simp [TextII.setToBits, TextII.bitsToSet, h]`"
  cases h : s n <;> simp [TextII.setToBits, TextII.bitsToSet, h]

NewDefinition TextII.setToBits

Conclusion "
### 証明を振り返る
元の成分が `true` なら位置が記録され、`false` なら記録されません。どの位置でも判定は元の値を返します。任意の集合について所属を判定する `TextII.setToBits` には古典論理を使っています。
"
