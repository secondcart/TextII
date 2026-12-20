import Game.Topics.Maps

World "Maps"
Level 20
Title "制限した写像の像と部分集合の像"

Introduction "
第18問の「定義域を制限してから像を取る」と、第19問の「元の写像で S の像を取る」を比べます。S への所属の証明は、等式の左右でそれぞれどこにありますか。
"

/-- 制限した写像の像と部分集合の像。 -/
Statement {α β : Type*} (f : α → β) (S : Set α) : Set.range (TextII.restrictTo f S) = Set.image f S := by
  Hint "一つの出力を固定し、二通りの像の所属条件を外延性で比べましょう。"
  Hint (hidden := true) "入力例　`ext y`"
  ext y
  Hint "まず制限した写像の入力から、元の写像の入力と所属の証明を取り出す方向です。"
  Hint (hidden := true) "入力例　`constructor`"
  constructor
  Hint "制限した写像の像に属すると仮定します。"
  Hint (hidden := true) "入力例　`intro h`"
  intro h
  Hint "部分型の入力と等式を取り出します。"
  Hint (hidden := true) "入力例　`rcases {h} with ⟨x, hx⟩`"
  rcases h with ⟨x, hx⟩
  Hint "値・所属証明・出力の等号を渡します。"
  Hint (hidden := true) "入力例　`exact ⟨{x}.val, {x}.property, {hx}⟩`"
  exact ⟨x.val, x.property, hx⟩
  Hint "逆向きの所属を仮定します。"
  Hint (hidden := true) "入力例　`intro h`"
  intro h
  Hint "入力・所属証明・等式を取り出します。"
  Hint (hidden := true) "入力例　`rcases {h} with ⟨x, hxS, hx⟩`"
  rcases h with ⟨x, hxS, hx⟩
  Hint "入力と所属証明を部分型にまとめます。"
  Hint (hidden := true) "入力例　`exact ⟨⟨{x}, {hxS}⟩, {hx}⟩`"
  exact ⟨⟨x, hxS⟩, hx⟩

Conclusion "
### 紙の証明
制限写像の値 y には入力 x があり、x の値は S に属します。よって y は S の像に入ります。逆に S の元と所属の証明を組にすれば制限写像の入力が作れ、同じ y を出力します。
"
