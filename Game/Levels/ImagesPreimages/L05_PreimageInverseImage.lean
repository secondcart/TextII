import Game.Topics.ImagesPreimages

open Set

World "ImagesPreimages"
Level 5
Title "逆写像による像と逆像"

Introduction "
前回の両側の逆写像の条件を使います。逆像そのものは全単射性なしに定義できますが、逆写像があればその像と一致します。
"

/-- 逆写像による像と逆像。 -/
Statement {α β : Type*} (f : α → β) (g : β → α) (hl : Function.LeftInverse g f) (hr : Function.RightInverse g f) (T : Set β) : f ⁻¹' T = g '' T := by
  Hint (strict := true) "集合の等号を所属条件の同値に帰着します。"
  Hint (hidden := true) (strict := true) "入力例　`apply Set.ext`"
  apply Set.ext
  Hint (strict := true) "定義域の任意の入力 x を取ります。"
  Hint (hidden := true) (strict := true) "入力例　`intro x`"
  intro x
  Hint (strict := true) "左辺は逆像、右辺は逆写像による像の所属です。"
  Hint (hidden := true) (strict := true) "入力例　`change {f} {x} ∈ {T} ↔ ∃ y ∈ {T}, {g} y = {x}`"
  change f x ∈ T ↔ ∃ y ∈ T, g y = x
  Hint (strict := true) "同値を二方向に分けます。最初は `{f} {x} ∈ {T} → ∃ y ∈ {T}, {g} y = {x}` です。"
  Hint (hidden := true) (strict := true) "入力例　`constructor`"
  constructor
  Hint (strict := true) "{f} {x} が {T} に属すると仮定します。"
  Hint (hidden := true) (strict := true) "入力例　`intro hx`"
  intro hx
  Hint (strict := true) "像の証人に {f} {x} を選びます。"
  Hint (hidden := true) (strict := true) "入力例　`refine ⟨{f} {x}, {hx}, ?_⟩`"
  refine ⟨f x, hx, ?_⟩
  Hint (strict := true) "左逆写像の条件で {g} ({f} {x}) = {x} を示します。"
  Hint (hidden := true) (strict := true) "入力例　`exact {hl} {x}`"
  exact hl x
  Hint (strict := true) "逆方向：逆写像による像への所属を仮定します。"
  Hint (hidden := true) (strict := true) "入力例　`intro h`"
  intro h
  Hint (strict := true) "証人 y と所属 hy、等号 hgy を取り出します。"
  Hint (hidden := true) (strict := true) "入力例　`rcases {h} with ⟨y, hy, hgy⟩`"
  rcases h with ⟨y, hy, hgy⟩
  Hint (strict := true) "{x} を {g} {y} に置き換え、右逆写像の条件で {f} ({g} {y}) を {y} に戻します。"
  Hint (hidden := true) (strict := true) "入力例　`rw [← {hgy}, {hr} {y}]`"
  rw [← hgy, hr y]
  Hint (strict := true) "{y} が {T} に属することを使います。"
  Hint (hidden := true) (strict := true) "入力例　`exact {hy}`"
  exact hy

Conclusion "
### 証明を振り返る
g が両側の逆写像なら、f x ∈ T から x = g (f x) が得られます。逆に y ∈ T なら f (g y) = y なので、逆像は g による像と一致します。
"
