import Game.Topics.CardinalityBijections

open Set

World "CardinalityBijections"
Level 3
Title "命題18.2：反射性"

Introduction "恒等写像は全単射です。Equiv.refl は恒等写像を全単射としてまとめたものです。"

/-- 命題18.2：反射性。 -/
Statement (α : Type*) : TextII.SameSize α α := by
  Hint "恒等全単射を証人として選びます。"
  exact ⟨Equiv.refl α⟩

NewTheorem TextII.sameSizeIffBijective

Conclusion "ここで証明した内容を次の問題でも利用します。"
