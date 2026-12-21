import Game.Topics.CompositionQuotients

World "CompositionQuotients"
Level 32
Title "商型から像への写像は単射"

Introduction "
第31問の写像が二つの類を同じ値に送ったとします。各類を代表元で書き直すと、第28問の同値関係について何が言えるでしょうか。
"

/-- 商型から像への写像は単射。 -/
Statement {α β : Type*} (f : α → β) : Function.Injective (TextII.quotientToRange f) := by
  Hint "任意の二つの商型の元と出力の等号を導入します。"
  Hint (hidden := true) "入力例　`intro q r hqr`"
  intro q r hqr
  Hint (strict := true) "{q} の代表元 a を得ます。"
  Hint (hidden := true) (strict := true) "入力例　`rcases TextII.projectionSurjective (TextII.fiberSetoid {f}) {q} with ⟨a, ha⟩`"
  rcases TextII.projectionSurjective (TextII.fiberSetoid f) q with ⟨a, ha⟩
  Hint (strict := true) "{r} の代表元 b を得ます。"
  Hint (hidden := true) (strict := true) "入力例　`rcases TextII.projectionSurjective (TextII.fiberSetoid {f}) {r} with ⟨b, hb⟩`"
  rcases TextII.projectionSurjective (TextII.fiberSetoid f) r with ⟨b, hb⟩
  Hint "出力の等号を代表元の形に書き換えます。"
  Hint (hidden := true) "入力例　`rw [← {ha}, ← {hb}] at {hqr}`"
  rw [← ha, ← hb] at hqr
  Hint "目標も代表元の形に書き換えます。"
  Hint (hidden := true) "入力例　`rw [← {ha}, ← {hb}]`"
  rw [← ha, ← hb]
  Hint (strict := true) "像の元としての等号 {hqr} の両辺から、`Subtype.val` で値だけを取り出します。"
  Hint (hidden := true) (strict := true) "入力例　`have heq : {f} {a} = {f} {b} := congrArg Subtype.val {hqr}`"
  have heq : f a = f b := congrArg Subtype.val hqr
  Hint "同値性から商型の等号を導きます。"
  Hint (hidden := true) "入力例　`exact Quotient.sound {heq}`"
  exact Quotient.sound heq

Conclusion "
### 証明を振り返る
出力が等しい二つの類から代表元を取ると、代表元は定義により同値です。`congrArg Subtype.val hqr` で取り出した出力の等号を `Quotient.sound` に渡すと、類そのものが一致します。
"
