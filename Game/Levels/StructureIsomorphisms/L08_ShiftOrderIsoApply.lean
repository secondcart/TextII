import Game.Topics.StructureIsomorphisms

open Set

World "StructureIsomorphisms"
Level 8
Title "1 だけ移す写像は順序同型"

Introduction "
第7問の同値を全単射に添えると、何を記録できるでしょうか。

`OrderIso` は順序同型を表し、`α ≃o β` と書きます。`TextII.shiftOrderIso` の写像は第3問と同じです。
"

/-- 1 だけ移す写像は順序同型。 -/
Statement (x y : ℤ) : TextII.shiftOrderIso x ≤ TextII.shiftOrderIso y ↔ x ≤ y := by
  Hint "同じ写像について、比較の両方向を一度に示した第7問の定理を使いましょう。"
  Hint (hidden := true) "入力例　`exact TextII.shiftOrderIff {x} {y}`"
  exact TextII.shiftOrderIff x y

NewDefinition TextII.shiftOrderIso OrderIso
NewTheorem TextII.shiftOrderIff

Conclusion "
### 証明を振り返る
整数を 1 だけ移す全単射は順序を保ち、反映します。第5問と合わせると、同じ写像でも注目する構造によって判定が変わることが分かります。

### 紙で考える課題
整数の全単射 `n ↦ n + 1`、`n ↦ -n`、`n ↦ n` について、加法を保つか、通常の順序を保つかを表にしましょう。保つ場合は理由を、保たない場合は反例を書いてください。
"
