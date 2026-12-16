import Game.Topics.StructureIsomorphisms

open Set

World "StructureIsomorphisms"
Level 23
Title "加法を保つ全単射の逆も加法を保つ"

Introduction "
整数 n を偶数 2n に送ります。値を偶数の部分型に入れるには偶数である証明が必要です。二つの値を比べるときには整数の等式に戻せます。

二項演算の存在だけを仮定し、群や環の法則は使いません。
"

/-- 加法を保つ全単射の逆も加法を保つ。 -/
Statement {α β : Type*} [Add α] [Add β] (e : α ≃ β) (h : TextII.PreservesAdd e) : TextII.PreservesAdd e.symm := by
  Hint (strict := true) "終域の二元を取ります。"
  Hint (hidden := true) (strict := true) "入力例　`intro u v`"
  intro u v
  Hint (strict := true) "単射を両辺に適用した等号を証明すれば十分です。"
  Hint (hidden := true) (strict := true) "入力例　`apply {e}.injective`"
  apply e.injective
  Hint (strict := true) "右辺の加法を保存する仮定で書き換えます。"
  Hint (hidden := true) (strict := true) "入力例　`rw [{h} ({e}.symm {u}) ({e}.symm {v})]`"
  rw [h (e.symm u) (e.symm v)]
  Hint (strict := true) "逆写像との合成を三箇所で書き換えます。"
  Hint (hidden := true) (strict := true) "入力例　`rw [{e}.apply_symm_apply ({u} + {v}), {e}.apply_symm_apply {u}, {e}.apply_symm_apply {v}]`"
  rw [e.apply_symm_apply (u + v), e.apply_symm_apply u, e.apply_symm_apply v]

NewTheorem TextII.evenDoubleAdd

Conclusion "
### 紙の証明
終域の二元を逆写像で戻して和を取る。この和を元の写像で送ると、加法の保存と逆写像の性質から初めの二元の和になる。両辺に逆写像を作用させれば求める等式が得られる。
"
