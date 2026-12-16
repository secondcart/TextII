import Game.Topics.UncountableSets

open Set
open scoped Topology BigOperators

World "UncountableSets"
Level 40
Title "列を集合に変換して復元する"

Introduction "列を集合に変換して復元する。\n\nこの問題の最初の方針：任意の入力での値の一致を示す。まず表示ヒントを参考に考え、入力が分からなければ Next hint を開きましょう。"

/-- 列を集合に変換して復元する。 -/
Statement (s : TextII.BitSeq) : TextII.setToBits (TextII.bitsToSet s) = s := by
  Hint "列の等号を成分ごとの等号に帰着します。"
  Hint (hidden := true) "入力例：`funext n`。変数名は画面に合わせてください。"
  funext n
  Hint "第n成分が false または true のそれぞれで、所属を判定した真偽値が元と同じになります。"
  Hint (hidden := true) "入力例：`cases h : s n <;> simp [TextII.setToBits, TextII.bitsToSet, h]`。変数名は画面に合わせてください。"
  cases h : s n <;> simp [TextII.setToBits, TextII.bitsToSet, h]

NewDefinition TextII.setToBits
NewTheorem TextII.bitsRoundTrip

Conclusion "証明完了。次の問題でも今回の考え方を利用します。\n\n### 証明の流れとLeanの対応\n1. 任意の入力での値の一致を示す。 列の等号を成分ごとの等号に帰着します。 Lean：`funext n`\n2. 現在のゴールに対応する証明操作を行う。 第n成分が false または true のそれぞれで、所属を判定した真偽値が元と同じになります。 Lean：`cases h : s n <;> simp [TextII.setToBits, TextII.bitsToSet, h]`"
