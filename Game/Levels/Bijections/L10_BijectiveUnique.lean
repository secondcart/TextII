import Game.Topics.Bijections

World "Bijections"
Level 10
Title "全単射と入力の一意存在"

Introduction "全単射では出力ごとに入力がただ一つ存在します。第4ワールドの一意存在量化を再利用します。"

/-- 全単射と入力の一意存在。 -/
Statement {α β : Type*} (f : α → β) : Function.Bijective f ↔ ∀ y : β, ∃! x : α, f x = y := by
  Hint "同値の両方向を証明します。"
  constructor
  Hint "全単射性を仮定し、任意の出力 y を取ります。"
  intro hf y
  Hint "単射性 hi と全射性 hs を取り出します。"
  rcases hf with ⟨hi, hs⟩
  Hint "全射性から出力 y を与える入力 x を得ます。"
  rcases hs y with ⟨x, hx⟩
  Hint "x とその出力の等号を与え、一意性を残します。"
  refine ⟨x, hx, ?_⟩
  Hint "別の候補 z と f z = y を取ります。"
  intro z hz
  Hint "二つの値が同じ y に等しいので、出力同士の等号を得ます。"
  have heq : f z = f x := hz.trans hx.symm
  Hint "単射性を使って z = x を得ます。"
  exact hi heq
  Hint "逆方向：すべての出力に入力が一意に存在すると仮定します。"
  intro h
  Hint "単射性と全射性を別々に証明します。"
  constructor
  Hint "二つの入力と出力の等号を取ります。"
  intro a b hab
  Hint "出力 f a に対応する唯一の入力を得ます。"
  rcases h (f a) with ⟨x, hx, huniq⟩
  Hint "a も出力 f a を与えるので、その唯一の入力に等しいです。"
  have ha : a = x := huniq a rfl
  Hint "b も同じ出力を与えるので、同じ唯一の入力に等しいです。"
  have hb : b = x := huniq b hab.symm
  Hint "a と b がともに x に等しいことを使います。"
  exact ha.trans hb.symm
  Hint "全射性：任意の出力 y を取ります。"
  intro y
  Hint "一意存在の証明を分解します。"
  rcases h y with ⟨x, hx, huniq⟩
  Hint "一意性は不要で、入力とその出力の等号を与えます。"
  exact ⟨x, hx⟩


Conclusion "存在は全射性、一意性は単射性に対応しています。"
