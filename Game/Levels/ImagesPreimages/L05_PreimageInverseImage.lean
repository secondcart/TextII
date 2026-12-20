import Game.Topics.ImagesPreimages

open Set

World "ImagesPreimages"
Level 5
Title "逆写像による像と逆像"

Introduction "
第14回のように g が f の両側の逆写像だとします。T に届く入力を集める方法と、T の元を g で写す方法が同じ集合を与えることを示しましょう。左右の逆の条件をどこで使い分けますか。
"

/-- 逆写像による像と逆像。 -/
Statement {α β : Type*} (f : α → β) (g : β → α) (hl : Function.LeftInverse g f) (hr : Function.RightInverse g f) (T : Set β) : f ⁻¹' T = g '' T := by
  Hint "集合の外延性で、任意の入力 x について左右の所属条件を比べましょう。"
  Hint (hidden := true) "入力例　`ext x`"
  ext x
  Hint "左辺は逆像、右辺は逆写像による像の所属です。"
  Hint (hidden := true) "入力例　`change {f} {x} ∈ {T} ↔ ∃ y ∈ {T}, {g} y = {x}`"
  change f x ∈ T ↔ ∃ y ∈ T, g y = x
  Hint "同値を二方向に分けます。最初は `{f} {x} ∈ {T} → ∃ y ∈ {T}, {g} y = {x}` です。"
  Hint (hidden := true) "入力例　`constructor`"
  constructor
  Hint "{f} {x} が {T} に属すると仮定します。"
  Hint (hidden := true) "入力例　`intro hx`"
  intro hx
  Hint "`{g}` で写したときに {x} に戻り、しかも {T} に入る値は何でしょうか。"
  Hint (hidden := true) "入力例　`refine ⟨{f} {x}, {hx}, ?_⟩`"
  refine ⟨f x, hx, ?_⟩
  Hint "左逆写像の条件で {g} ({f} {x}) = {x} を示します。"
  Hint (hidden := true) "入力例　`exact {hl} {x}`"
  exact hl x
  Hint "逆方向：逆写像による像への所属を仮定します。"
  Hint (hidden := true) "入力例　`intro h`"
  intro h
  Hint "証人 y と所属 hy、等号 hgy を取り出します。"
  Hint (hidden := true) "入力例　`rcases {h} with ⟨y, hy, hgy⟩`"
  rcases h with ⟨y, hy, hgy⟩
  Hint "{x} を {g} {y} に置き換え、右逆写像の条件で {f} ({g} {y}) を {y} に戻します。"
  Hint (hidden := true) "入力例　`rw [← {hgy}, {hr} {y}]`"
  rw [← hgy, hr y]
  Hint "{y} が {T} に属することを使います。"
  Hint (hidden := true) "入力例　`exact {hy}`"
  exact hy

Conclusion "
### 証明を振り返る
g が両側の逆写像なら、f x ∈ T から x = g (f x) が得られます。逆に y ∈ T なら f (g y) = y なので、逆像は g による像と一致します。
"
