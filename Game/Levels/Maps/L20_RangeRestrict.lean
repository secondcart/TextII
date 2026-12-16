import Game.Topics.Maps

World "Maps"
Level 20
Title "制限した写像の像と部分集合の像"

Introduction "
二つの集合の像の証人は数学的には同じ入力ですが、部分型では入力と所属証明を一つにまとめています。
"

/-- 制限した写像の像と部分集合の像。 -/
Statement {α β : Type*} (f : α → β) (S : Set α) : Set.range (TextII.restrictTo f S) = Set.image f S := by
  Hint (strict := true) "集合の外延性を適用します。"
  Hint (hidden := true) (strict := true) "入力例　`apply Set.ext`"
  apply Set.ext
  Hint (strict := true) "任意の出力 y を取ります。"
  Hint (hidden := true) (strict := true) "入力例　`intro y`"
  intro y
  Hint (strict := true) "同値を二方向に分けます。最初は `{y} ∈ range (TextII.restrictTo {f} {S}) → {y} ∈ {f} '' {S}` です。"
  Hint (hidden := true) (strict := true) "入力例　`constructor`"
  constructor
  Hint (strict := true) "制限した写像の像に属すると仮定します。"
  Hint (hidden := true) (strict := true) "入力例　`intro h`"
  intro h
  Hint (strict := true) "部分型の入力と等式を取り出します。"
  Hint (hidden := true) (strict := true) "入力例　`rcases {h} with ⟨x, hx⟩`"
  rcases h with ⟨x, hx⟩
  Hint (strict := true) "値・所属証明・出力の等号を渡します。"
  Hint (hidden := true) (strict := true) "入力例　`exact ⟨{x}.val, {x}.property, {hx}⟩`"
  exact ⟨x.val, x.property, hx⟩
  Hint (strict := true) "逆向きの所属を仮定します。"
  Hint (hidden := true) (strict := true) "入力例　`intro h`"
  intro h
  Hint (strict := true) "入力・所属証明・等式を取り出します。"
  Hint (hidden := true) (strict := true) "入力例　`rcases {h} with ⟨x, hxS, hx⟩`"
  rcases h with ⟨x, hxS, hx⟩
  Hint (strict := true) "入力と所属証明を部分型にまとめます。"
  Hint (hidden := true) (strict := true) "入力例　`exact ⟨⟨{x}, {hxS}⟩, {hx}⟩`"
  exact ⟨⟨x, hxS⟩, hx⟩

Conclusion "
### 紙の証明
制限写像の値 y には入力 x があり、x の値は S に属します。よって y は S の像に入ります。逆に S の元と所属の証明を組にすれば制限写像の入力が作れ、同じ y を出力します。
"
