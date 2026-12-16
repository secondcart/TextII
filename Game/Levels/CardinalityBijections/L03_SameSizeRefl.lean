import Game.Topics.CardinalityBijections

open Set

World "CardinalityBijections"
Level 3
Title "命題18.2：反射性"

Introduction "恒等写像は全単射です。Equiv.refl は恒等写像を全単射としてまとめたものです。"

/-- 命題18.2：反射性。 -/
Statement (α : Type*) : TextII.SameSize α α := by
  Hint "恒等全単射を証人として選びます。"
  Hint (hidden := true) "入力例：`exact ⟨Equiv.refl α⟩`。変数名は画面に合わせてください。"
  exact ⟨Equiv.refl α⟩

NewTheorem TextII.sameSizeIffBijective

Conclusion "ここで証明した内容を次の問題でも利用します。\n\n### 証明の流れとLeanの対応\n1. 得られた証明を現在の結論に適用する。 恒等全単射を証人として選びます。 Lean：`exact ⟨Equiv.refl α⟩`"
