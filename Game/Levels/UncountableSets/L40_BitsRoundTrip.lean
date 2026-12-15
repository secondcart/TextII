import Game.Topics.UncountableSets

open Set
open scoped Topology BigOperators

World "UncountableSets"
Level 40
Title "列を集合に変換して復元する"

Introduction "列を集合に変換して復元する。仮定とゴールの対応を一つずつ確認しましょう。"

/-- 列を集合に変換して復元する。 -/
Statement (s : TextII.BitSeq) : TextII.setToBits (TextII.bitsToSet s) = s := by
  Hint "列の等号を成分ごとの等号に帰着します。"
  funext n
  Hint "第n成分が false または true のそれぞれで、所属を判定した真偽値が元と同じになります。"
  cases h : s n <;> simp [TextII.setToBits, TextII.bitsToSet, h]

NewDefinition TextII.setToBits
NewTheorem TextII.bitsRoundTrip

Conclusion "証明完了。次の問題でも今回の考え方を利用します。"
