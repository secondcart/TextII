import Game.Topics.Maps

World "Maps"
Level 20
Title "制限した写像の像と部分集合の像"

Introduction "二つの集合の像の証人は数学的には同じ入力ですが、部分型では入力と所属証明を一つにまとめています。"

/-- 制限した写像の像と部分集合の像。表示された命題を証明してください。 -/
Statement {α β : Type*} (f : α → β) (S : Set α) : Set.range (TextII.restrictTo f S) = Set.image f S := by
  Hint "集合の外延性を適用します。"
  apply Set.ext
  Hint "任意の出力 y を取ります。"
  intro y
  Hint "二つの所属条件を存在命題に直します。"
  change (∃ x : {x : α // x ∈ S}, f x.val = y) ↔ (∃ x ∈ S, f x = y)
  Hint "両方向を証明します。"
  constructor
  Hint "制限した写像の像に属すると仮定します。"
  intro h
  Hint "部分型の入力と等式を取り出します。"
  rcases h with ⟨x, hx⟩
  Hint "値・所属証明・出力の等号を渡します。"
  exact ⟨x.val, x.property, hx⟩
  Hint "逆向きの所属を仮定します。"
  intro h
  Hint "入力・所属証明・等式を取り出します。"
  rcases h with ⟨x, hxS, hx⟩
  Hint "入力と所属証明を部分型にまとめます。"
  exact ⟨⟨x, hxS⟩, hx⟩

Conclusion "部分型による制限と部分集合の像の関係が証明できました。"
