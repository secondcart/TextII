import Game.Topics.ChoiceAxiom

open Set

World "ChoiceAxiom"
Level 39
Title "合併はもとの各集合の上界になる"

Introduction "
第38問で合併が真のイデアルだと分かりました。それが包含順序で族の上界だと示すには、どの所属条件を使えばよいでしょうか。
"

/-- 合併はもとの各集合の上界になる。 -/
Statement {R : Type*} [CommRing R] (C : Set (Set R)) (J : Set R) (hJ : J ∈ C) : J ⊆ ⋃₀ C := by
  Hint "`{J}` に入っている元を一つ固定しましょう。"
  Hint (hidden := true) "入力例　`intro a ha`"
  intro a ha
  Hint "その元が来た集合を `{J}` 自身にすれば、`Set.mem_sUnion.mpr` に何を渡せますか。"
  Hint (hidden := true) "入力例　`exact Set.mem_sUnion.mpr ⟨{J}, {hJ}, {ha}⟩`"
  exact Set.mem_sUnion.mpr ⟨J, hJ, ha⟩

NewTheorem TextII.idealUnionBound
DisabledTheorem TextII.idealUnionBound

Conclusion "
### 証明を振り返る
`J ∈ C` なら `J` のどの元も `⋃₀ C` に入ります。この包含にはイデアルの性質も鎖の仮定も使いません。合併が要求された族に属するかどうかは、第38問で別に確認しています。
"
