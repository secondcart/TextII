import Game.Topics.ZFCAxioms

open Set

World "ZFCAxioms"
Level 20
Title "型付き集合で写像の像を作る"

Introduction "
第19問で値を集めた操作に、型付きの写像 `f : α → β` ではどの集合演算が対応するでしょうか。
"

/-- 型付き集合で写像の像を作る。 -/
Statement {α β : Type*} (A : Set α) (f : α → β) : ∃ B : Set β, ∀ y : β, y ∈ B ↔ ∃ x ∈ A, f x = y := by
  Hint "第15回で学んだ `{A}` の像を、終域の部分集合として指定します。"
  Hint (hidden := true) "入力例　`refine ⟨{f} '' {A}, ?_⟩`"
  refine ⟨f '' A, ?_⟩
  Hint "候補に入るかを調べる値を固定します。"
  Hint (hidden := true) "入力例　`intro y`"
  intro y
  Hint "像の所属条件と、入力が存在するという右辺を定義に沿って読み比べます。"
  Hint (hidden := true) "入力例　`rfl`"
  rfl

Conclusion "
### 証明を振り返る
`f '' A` は、`A` の元から届くという条件を終域 `β` の上で書いた集合です。この型付きの像の構成だけで、抽象的な `E` に対する置換の仮定が導かれるわけではありません。
"
