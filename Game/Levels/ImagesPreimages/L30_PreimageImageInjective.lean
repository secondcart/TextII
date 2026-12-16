import Game.Topics.ImagesPreimages

open Set

World "ImagesPreimages"
Level 30
Title "単射なら像の逆像は元の集合"

Introduction "
1 と −1 は異なるのに平方は一致します。像を取るときにどの情報が失われるか、この二つの入力で調べましょう。

単射の場合は余計な入力が追加されません。
"

/-- 単射なら像の逆像は元の集合。 -/
Statement {α β : Type*} (f : α → β) (hf : Function.Injective f) (S : Set α) : f ⁻¹' (f '' S) = S := by
  Hint (strict := true) "双方向の包含を証明します。"
  Hint (hidden := true) (strict := true) "入力例　`apply Set.Subset.antisymm`"
  apply Set.Subset.antisymm
  Hint (strict := true) "像の逆像に属する任意の入力 x を取ります。"
  Hint (hidden := true) (strict := true) "入力例　`intro x hx`"
  intro x hx
  Hint (strict := true) "{S} に属し {f} {x} と同じ値を与える入力 s を取り出します。"
  Hint (hidden := true) (strict := true) "入力例　`rcases {hx} with ⟨s, hs, heq⟩`"
  rcases hx with ⟨s, hs, heq⟩
  Hint (strict := true) "単射性から入力の等号を得ます。途中で使う `{s} = {x}` を先に示しましょう。"
  Hint (hidden := true) (strict := true) "入力例　`have he : {s} = {x} := {hf} {heq}`"
  have he : s = x := hf heq
  Hint (strict := true) "{x} を {s} に書き換えます。"
  Hint (hidden := true) (strict := true) "入力例　`rw [← {he}]`"
  rw [← he]
  Hint (strict := true) "目標は `{s} ∈ {S}` です。{s} の所属を使います。"
  Hint (hidden := true) (strict := true) "入力例　`exact {hs}`"
  exact hs
  Hint (strict := true) "逆方向は像と逆像の包含の一般定理です。"
  Hint (hidden := true) (strict := true) "入力例　`exact TextII.subsetPreimageImage {f} {S}`"
  exact TextII.subsetPreimageImage f S

NewTheorem TextII.subsetPreimageImage

Conclusion "
### 証明を振り返る
S の像に f x が入ると、S の中に x と同じ値を取る元があります。単射ならそれは x 自身なので、逆像を取っても元は増えません。
"
