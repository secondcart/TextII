import Game.Topics.ChoiceAxiom

open Set

World "ChoiceAxiom"
Level 24
Title "鎖の二つの元を比較する"

Introduction "
包含で並ぶ族のどの二元も比較できるとき、その族を鎖と呼びます。同じ集合を二回選んだ場合にも比較できるでしょうか。

`IsChain` は異なる二元の比較を要求します。包含は反射的なので、`hC.total` を使えば一致する場合も扱えます。集合の順序 `X ≤ Y` は `X ⊆ Y` を表します。
"

/-- 鎖の二つの元を比較する。 -/
Statement (C : Set (Set (Fin 3))) (hC : IsChain (fun X Y : Set (Fin 3) => X ≤ Y) C) (X Y : Set (Fin 3)) (hX : X ∈ C) (hY : Y ∈ C) : X ⊆ Y ∨ Y ⊆ X := by
  Hint "`{X} ≠ {Y}` を仮定せずに比較できるよう、`{hC}.total` に二つの所属を渡しましょう。"
  Hint (hidden := true) "入力例　`exact {hC}.total {hX} {hY}`"
  exact hC.total hX hY

NewDefinition IsChain
NewTheorem IsChain.total TextII.choiceChainComparable
DisabledTheorem TextII.choiceChainComparable

Conclusion "
### 証明を振り返る
二元が異なれば鎖の仮定が使え、等しければ自分自身を含むことが使えます。`hC.total hX hY` はこの両方を一つにまとめています。
"
