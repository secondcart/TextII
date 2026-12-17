import Game.Doc.CoreObjects
import Game.Topics.FiniteInfinite

World "FiniteInfinite"
Level 35
Title "Dedekind無限なら無限"

Introduction "
Dedekind無限とは自分自身の真部分集合と全単射が存在することです。逆方向は選択に関する問題を含むので今回は証明しません。既存の `Infinite.of_injective_to_set` を使用し、公理依存性の検証は別途必要です。
"

/-- Dedekind無限なら無限。 -/
Statement {α : Type*} (S : Set α) (hS : S ≠ Set.univ) (e : α ≃ S) : Infinite α := by
  Hint "全単射から単射性を取り出して無限性の定理を適用します。"
  Hint (hidden := true) "入力例　`exact Infinite.of_injective_to_set {hS} {e}.injective`"
  exact Infinite.of_injective_to_set hS e.injective

NewDefinition Infinite
NewTheorem TextII.evensProper Infinite.of_injective_to_set

Conclusion "
### 証明を振り返る
有限なら真部分集合の要素数は元より小さくなり、全単射の存在と矛盾します。真部分集合と全単射を持つ集合は無限です。
"
