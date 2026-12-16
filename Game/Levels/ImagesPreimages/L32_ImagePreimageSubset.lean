import Game.Topics.ImagesPreimages

open Set

World "ImagesPreimages"
Level 32
Title "逆像の像からの包含"

Introduction "
T のうち実際に写像が届く値はどれでしょうか。逆像に戻ってもう一度写すと、原像をもつ元だけが残ります。

像と逆像の包含とは操作の順序が反対です。今度は終域の部分集合から始めます。
"

/-- 逆像の像からの包含。 -/
Statement {α β : Type*} (f : α → β) (T : Set β) : f '' (f ⁻¹' T) ⊆ T := by
  Hint (strict := true) "逆像の像に属する任意の出力 y を取ります。"
  Hint (hidden := true) (strict := true) "入力例　`intro y hy`"
  intro y hy
  Hint (strict := true) "逆像に属する入力 x と出力の等号を得ます。"
  Hint (hidden := true) (strict := true) "入力例　`rcases {hy} with ⟨x, hx, heq⟩`"
  rcases hy with ⟨x, hx, heq⟩
  Hint (strict := true) "逆像の所属を展開します。仮定の型を定義の中身で読み替えます。"
  Hint (hidden := true) (strict := true) "入力例　`change {f} {x} ∈ {T} at {hx}`"
  change f x ∈ T at hx
  Hint (strict := true) "{f} {x} を {y} に書き換えます。"
  Hint (hidden := true) (strict := true) "入力例　`rw [{heq}] at {hx}`"
  rw [heq] at hx
  Hint (strict := true) "{y} が {T} に属することが得られました。"
  Hint (hidden := true) (strict := true) "入力例　`exact {hx}`"
  exact hx

Conclusion "
### 紙の証明
T の逆像の元 x には f(x) ∈ T が成り立ちます。したがって、その逆像の像に属する任意の y は、このような f(x) として T に属します。
"
