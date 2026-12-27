import Game.Topics.StructureIsomorphisms

open Set

World "StructureIsomorphisms"
Level 23
Title "加法を保つ全単射の逆も加法を保つ"

Introduction "
加法を保つ全単射の逆も加法を保つでしょうか。第16問の順序の場合を思い出し、今度は加法のある任意の二つの型で考えます。

`[Add α]` と `[Add β]` は加法が定義されているという仮定です。結合法則や交換法則は仮定していません。
"

/-- 加法を保つ全単射の逆も加法を保つ。 -/
Statement {α β : Type*} [Add α] [Add β] (e : α ≃ β) (h : TextII.PreservesAdd e) : TextII.PreservesAdd e.symm := by
  Hint "逆写像の入力を二つ取ります。"
  Hint (hidden := true) "入力例　`intro u v`"
  intro u v
  Hint "二つの式が等しいことを、元の単射で写して確かめましょう。"
  Hint (hidden := true) "入力例　`apply {e}.injective`"
  apply e.injective
  Hint "写像が和に作用している側に、加法を保つ仮定を使います。"
  Hint (hidden := true) "入力例　`rw [{h} ({e}.symm {u}) ({e}.symm {v})]`"
  rw [h (e.symm u) (e.symm v)]
  Hint "逆写像で戻してから写す合成を、和と各項の三か所で簡約しましょう。"
  Hint (hidden := true) "入力例　`rw [{e}.apply_symm_apply ({u} + {v}), {e}.apply_symm_apply {u}, {e}.apply_symm_apply {v}]`"
  rw [e.apply_symm_apply (u + v), e.apply_symm_apply u, e.apply_symm_apply v]

NewTheorem TextII.evenDoubleAdd

Conclusion "
### 紙の証明
終域の二元を `u, v` とします。`e.symm (u + v)` を `e` で写すと `u + v` です。`e.symm u + e.symm v` を写しても、加法の保存から `u + v` になります。`e` は単射なので元の二式は等しくなります。
"
