import Game.Topics.Bijections

World "Bijections"
Level 18
Title "合成の等号から左逆写像の条件へ"

Introduction "第13ワールドの congrArg を利用して、合成写像の等号を値の等号に変えます。"

/-- 合成の等号から左逆写像の条件へ。 -/
Statement {α β : Type*} {f : α → β} {g : β → α} (hl : g ∘ f = id) : Function.LeftInverse g f := by
  Hint "任意の入力 x を取ります。"
  intro x
  Hint "写像の等号の両辺を x に適用して点ごとの等号を得ます。"
  exact congrArg (fun k : α → α => k x) hl


Conclusion "左逆写像の述語と合成の等号を結び付けました。"
