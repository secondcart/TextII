import Game.Topics.ImagesPreimages

open Set

World "ImagesPreimages"
Level 28
Title "像の逆像への包含"

Introduction "
1 と −1 は異なるのに平方は一致します。像を取るときにどの情報が失われるか、この二つの入力で調べましょう。

像を取って逆像を取ると、元の入力は必ず含まれます。
"

/-- 像の逆像への包含。 -/
Statement {α β : Type*} (f : α → β) (S : Set α) : S ⊆ f ⁻¹' (f '' S) := by
  Hint (strict := true) "{S} の任意の元 x を取ります。"
  Hint (hidden := true) (strict := true) "入力例　`intro x hx`"
  intro x hx
  Hint (strict := true) "第2問の像への所属の定理を使います。"
  Hint (hidden := true) (strict := true) "入力例　`exact TextII.imageIntro {f} {S} {x} {hx}`"
  exact TextII.imageIntro f S x hx

NewTheorem TextII.imageIntro

Conclusion "
### 紙の証明
S に属する任意の x について、x 自身を証人にすれば f(x) は S の像に属します。したがって x はその逆像に入ります。この包含に単射性は必要ありません。
"
