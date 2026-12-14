import Game.Topics.Bijections

World "Bijections"
Level 21
Title "定理14.3：逆写像の一意性"

Introduction "左逆写像 g と右逆写像 h があれば、その二つは等しくなります。講座の合成による calc 証明と同じ推論を、点ごとの等式で行います。"

/-- 定理14.3：逆写像の一意性。 -/
Statement {α β : Type*} (f : α → β) (g h : β → α) (hg : g ∘ f = id) (hh : f ∘ h = id) : g = h := by
  Hint "任意の y について g y = h y を証明します。"
  funext y
  Hint "g が左逆写像であることを取り出します。"
  have hl : Function.LeftInverse g f := TextII.leftFromComp hg
  Hint "h が右逆写像であることを取り出します。"
  have hr : Function.RightInverse h f := TextII.rightFromComp hh
  Hint "左逆の条件を入力 h y に適用します。"
  have heq : g (f (h y)) = h y := hl (h y)
  Hint "f (h y) を y に書き換えます。"
  rw [hr y] at heq
  Hint "g y = h y が得られました。"
  exact heq

NewTheorem TextII.bijectiveIffInverse

Conclusion "逆写像は存在すれば一意です。"
