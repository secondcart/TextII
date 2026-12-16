import Game.Topics.ImagesPreimages

open Set

World "ImagesPreimages"
Level 5
Title "逆写像による像と逆像"

Introduction "前回の両側の逆写像の条件を使います。逆像そのものは全単射性なしに定義できますが、逆写像があればその像と一致します。"

/-- 逆写像による像と逆像。 -/
Statement {α β : Type*} (f : α → β) (g : β → α) (hl : Function.LeftInverse g f) (hr : Function.RightInverse g f) (T : Set β) : f ⁻¹' T = g '' T := by
  Hint "集合の等号を所属条件の同値に帰着します。"
  Hint (hidden := true) "入力例：`apply Set.ext`。変数名は画面に合わせてください。"
  apply Set.ext
  Hint "定義域の任意の入力 x を取ります。"
  Hint (hidden := true) "入力例：`intro x`。変数名は画面に合わせてください。"
  intro x
  Hint "左辺は逆像、右辺は逆写像による像の所属です。"
  Hint (hidden := true) "入力例：`change f x ∈ T ↔ ∃ y ∈ T, g y = x`。変数名は画面に合わせてください。"
  change f x ∈ T ↔ ∃ y ∈ T, g y = x
  Hint "同値の二方向を分けます。"
  Hint (hidden := true) "入力例：`constructor`。変数名は画面に合わせてください。"
  constructor
  Hint "f x が T に属すると仮定します。"
  Hint (hidden := true) "入力例：`intro hx`。変数名は画面に合わせてください。"
  intro hx
  Hint "像の証人に f x を選びます。"
  Hint (hidden := true) "入力例：`refine ⟨f x, hx, ?_⟩`。変数名は画面に合わせてください。"
  refine ⟨f x, hx, ?_⟩
  Hint "左逆写像の条件で g (f x) = x を示します。"
  Hint (hidden := true) "入力例：`exact hl x`。変数名は画面に合わせてください。"
  exact hl x
  Hint "逆方向：逆写像による像への所属を仮定します。"
  Hint (hidden := true) "入力例：`intro h`。変数名は画面に合わせてください。"
  intro h
  Hint "証人 y と所属 hy、等号 hgy を取り出します。"
  Hint (hidden := true) "入力例：`rcases h with ⟨y, hy, hgy⟩`。変数名は画面に合わせてください。"
  rcases h with ⟨y, hy, hgy⟩
  Hint "x を g y に置き換え、右逆写像の条件で f (g y) を y に戻します。"
  Hint (hidden := true) "入力例：`rw [← hgy, hr y]`。変数名は画面に合わせてください。"
  rw [← hgy, hr y]
  Hint "y が T に属することを使います。"
  Hint (hidden := true) "入力例：`exact hy`。変数名は画面に合わせてください。"
  exact hy


Conclusion "同じ記号を使う理由を、二つの逆写像の条件から説明できました。\n\n### 証明の流れとLeanの対応\n1. 結論を導く定理の前提を新たな目標とする。 集合の等号を所属条件の同値に帰着します。 Lean：`apply Set.ext`\n2. 仮定を置くか、任意の対象を固定する。 定義域の任意の入力 x を取ります。 Lean：`intro x`\n3. 定義上等しい具体的な式に読み替える。 左辺は逆像、右辺は逆写像による像の所属です。 Lean：`change f x ∈ T ↔ ∃ y ∈ T, g y = x`\n4. 結論を構成する条件を個別に示す。 同値の二方向を分けます。 Lean：`constructor`\n5. 仮定を置くか、任意の対象を固定する。 f x が T に属すると仮定します。 Lean：`intro hx`\n6. 現在のゴールに対応する証明操作を行う。 像の証人に f x を選びます。 Lean：`refine ⟨f x, hx, ?_⟩`\n7. 得られた証明を現在の結論に適用する。 左逆写像の条件で g (f x) = x を示します。 Lean：`exact hl x`\n8. 仮定を置くか、任意の対象を固定する。 逆方向：逆写像による像への所属を仮定します。 Lean：`intro h`\n9. 仮定を分解し、必要な証人や条件を取り出す。 証人 y と所属 hy、等号 hgy を取り出します。 Lean：`rcases h with ⟨y, hy, hgy⟩`\n10. 等式または同値を用いて書き換える。 x を g y に置き換え、右逆写像の条件で f (g y) を y に戻します。 Lean：`rw [← hgy, hr y]`\n11. 得られた証明を現在の結論に適用する。 y が T に属することを使います。 Lean：`exact hy`"
