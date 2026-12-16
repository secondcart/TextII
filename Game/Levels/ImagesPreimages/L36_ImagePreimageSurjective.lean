import Game.Topics.ImagesPreimages

open Set

World "ImagesPreimages"
Level 36
Title "全射なら逆像の像は元の集合"

Introduction "
T のうち実際に写像が届く値はどれでしょうか。逆像に戻ってもう一度写すと、原像をもつ元だけが残ります。

全射なら終域に到達できない元がないので、逆像の像で元の集合に戻れます。
"

/-- 全射なら逆像の像は元の集合。 -/
Statement {α β : Type*} (f : α → β) (hf : Function.Surjective f) (T : Set β) : f '' (f ⁻¹' T) = T := by
  Hint (strict := true) "双方向の包含を証明します。"
  Hint (hidden := true) (strict := true) "入力例　`apply Set.Subset.antisymm`"
  apply Set.Subset.antisymm
  Hint (strict := true) "区間の問題の一般定理を使います。"
  Hint (hidden := true) (strict := true) "入力例　`exact TextII.imagePreimageSubset {f} {T}`"
  exact TextII.imagePreimageSubset f T
  Hint (strict := true) "逆方向：{T} に属する任意の出力 y を取ります。"
  Hint (hidden := true) (strict := true) "入力例　`intro y hy`"
  intro y hy
  Hint (strict := true) "全射性から {y} を与える入力 x を得ます。"
  Hint (hidden := true) (strict := true) "入力例　`rcases {hf} {y} with ⟨x, heq⟩`"
  rcases hf y with ⟨x, heq⟩
  Hint (strict := true) "{x} を像の証人に選び、逆像への所属を残します。"
  Hint (hidden := true) (strict := true) "入力例　`refine ⟨{x}, ?_, {heq}⟩`"
  refine ⟨x, ?_, heq⟩
  Hint (strict := true) "逆像への所属を展開します。目標を定義の中身で読み替えます。"
  Hint (hidden := true) (strict := true) "入力例　`change {f} {x} ∈ {T}`"
  change f x ∈ T
  Hint (strict := true) "{f} {x} を {y} に書き換えます。"
  Hint (hidden := true) (strict := true) "入力例　`rw [{heq}]`"
  rw [heq]
  Hint (strict := true) "目標は `{y} ∈ {T}` です。{y} の所属を使います。"
  Hint (hidden := true) (strict := true) "入力例　`exact {hy}`"
  exact hy

NewTheorem TextII.imagePreimageSubset

Conclusion "
### 証明を振り返る
T の任意の元には全射性から原像があります。その原像は T の逆像に属するので、再び像を取ったとき T のどの元も失われません。
"
