import Game.Topics.ImagesPreimages

open Set

World "ImagesPreimages"
Level 6
Title "像の包含を逆像の包含に読み替える"

Introduction "
S の元を写すと必ず T に入るという条件を、出力の側と入力の側から表してみましょう。第5問のような逆写像がなくても、二つの包含を言い換えられるでしょうか。
"

/-- 像の包含を逆像の包含に読み替える。 -/
Statement {α β : Type*} (f : α → β) (S : Set α) (T : Set β) : f '' S ⊆ T ↔ S ⊆ f ⁻¹' T := by
  Hint "出力についての包含から入力についての包含を導き、その逆も確かめます。"
  Hint (hidden := true) "入力例　`constructor`"
  constructor
  Hint "像が {T} に含まれると仮定し、{S} の元を一つ取ります。"
  Hint (hidden := true) "入力例　`intro h x hx`"
  intro h x hx
  Hint "逆像の条件を出力の所属として読み、仮定 {h} を使います。"
  Hint (hidden := true) "入力例　`apply {h}`"
  apply h
  Hint "どの入力を使うと、{S} の像への所属を示せますか。"
  Hint (hidden := true) "入力例　`exact ⟨{x}, {hx}, rfl⟩`"
  exact ⟨x, hx, rfl⟩
  Hint "逆方向では、入力についての包含を仮定し、像の元を一つ取ります。"
  Hint (hidden := true) "入力例　`intro h y hy`"
  intro h y hy
  Hint "出力 {y} を与えた入力と、二つの条件を取り出しましょう。"
  Hint (hidden := true) "入力例　`rcases {hy} with ⟨x, hx, heq⟩`"
  rcases hy with ⟨x, hx, heq⟩
  Hint "出力 {y} を、入力 {x} を使った式に戻します。"
  Hint (hidden := true) "入力例　`rw [← {heq}]`"
  rw [← heq]
  Hint "入力の所属 {hx} に包含の仮定を使います。逆像への所属を出力側で読みましょう。"
  Hint (hidden := true) "入力例　`exact {h} {hx}`"
  exact h hx

Conclusion "
### 証明を振り返る
左から右へは、`x ∈ S` なら `f x` が S の像に入るので、仮定から `f x ∈ T` です。逆に S が T の逆像に含まれれば、S のどの入力も T に届きます。したがって S の像は T に含まれます。どちらの方向にも逆写像は不要です。
"
