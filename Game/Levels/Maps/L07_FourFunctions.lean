import Game.Topics.Maps

World "Maps"
Level 7
Title "二元集合間の写像は四つ"

Introduction "
第6問で数えた写像を、定義域も終域も `Fin 2` の場合に調べます。二つの入力にそれぞれどんな値を割り当てられるか、まず手元で書き出してみましょう。
"

/-- 二元集合間の写像は四つ。 -/
Statement : Fintype.card (Fin 2 → Fin 2) = 4 := by
  Hint "第6問の公式で、入力の個数と出力の候補数にはそれぞれ何を入れますか。"
  Hint (hidden := true) "入力例　`exact TextII.finiteMapCard 2 2`"
  exact TextII.finiteMapCard 2 2

NewTheorem TextII.finiteMapCard

Conclusion "
### 証明を振り返る
二つの入力のそれぞれに二通りの値を指定できます。同じ値を二度選ぶ定値写像も含めると、全部で四通りです。

### 紙で考える課題

`Fin 2 → Fin 2` の写像をすべて挙げ、各行に `f 0` と `f 1` を書いた表を作りましょう。異なる入力の値が必ず異なる写像（単射）と、終域のどの元も値として現れる写像（全射）は、それぞれどれですか。
"
