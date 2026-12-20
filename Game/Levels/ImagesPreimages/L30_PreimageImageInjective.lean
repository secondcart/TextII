import Game.Topics.ImagesPreimages

open Set

World "ImagesPreimages"
Level 30
Title "単射なら像の逆像は元の集合"

Introduction "
第29問で余分な元が生じた理由を考えましょう。f が単射なら、S の外の入力に S の中の入力と同じ値を取らせることはできますか。
"

/-- 単射なら像の逆像は元の集合。 -/
Statement {α β : Type*} (f : α → β) (hf : Function.Injective f) (S : Set α) : f ⁻¹' (f '' S) = S := by
  Hint "双方向の包含を証明します。"
  Hint (hidden := true) "入力例　`apply Set.Subset.antisymm`"
  apply Set.Subset.antisymm
  Hint "像の逆像に属する任意の入力 x を取ります。"
  Hint (hidden := true) "入力例　`intro x hx`"
  intro x hx
  Hint "{S} に属し {f} {x} と同じ値を与える入力 s を取り出します。"
  Hint (hidden := true) "入力例　`rcases {hx} with ⟨s, hs, heq⟩`"
  rcases hx with ⟨s, hs, heq⟩
  Hint (strict := true) "二つの入力の出力が等しいとき、単射性からどんな等式を得られますか。"
  Hint (hidden := true) (strict := true) "入力例　`have he : {s} = {x} := {hf} {heq}`"
  have he : s = x := hf heq
  Hint "{x} を {s} に書き換えます。"
  Hint (hidden := true) "入力例　`rw [← {he}]`"
  rw [← he]
  Hint "目標は `{s} ∈ {S}` です。{s} の所属を使います。"
  Hint (hidden := true) "入力例　`exact {hs}`"
  exact hs
  Hint "逆方向は像と逆像の包含の一般定理です。"
  Hint (hidden := true) "入力例　`exact TextII.subsetPreimageImage {f} {S}`"
  exact TextII.subsetPreimageImage f S

NewTheorem TextII.subsetPreimageImage

Conclusion "
### 証明を振り返る
S の像に f x が入ると、S の中に x と同じ値を取る元があります。単射ならそれは x 自身なので、逆像を取っても元は増えません。
"
