import Game.Topics.CardinalityBijections

open Set

World "CardinalityBijections"
Level 24
Title "全射性の準備：g(b) が外側の場合"

Introduction "外側では a=g(b) が原像です。g の単射性で目的の等号を得ます。"

/-- 全射性の準備：g(b) が外側の場合。 -/
Statement {α β : Type*} (f : α → β) (g : β → α) (hg : Function.Injective g) (b : β) (hb : g b ∉ TextII.sbStar f g) : ∃ a : α, TextII.sbMap f g a = b := by
  Hint "g b を原像の候補にします。"
  Hint (hidden := true) "入力例：`refine ⟨g b, ?_⟩`。変数名は画面に合わせてください。"
  refine ⟨g b, ?_⟩
  Hint "g を適用した値の等号に帰着します。"
  Hint (hidden := true) "入力例：`apply hg`。変数名は画面に合わせてください。"
  apply hg
  Hint "外側の計算規則を使います。"
  Hint (hidden := true) "入力例：`exact TextII.sbOutside f g (g b) hb`。変数名は画面に合わせてください。"
  exact TextII.sbOutside f g (g b) hb

NewTheorem TextII.sbSurjInside

Conclusion "ここで証明した内容を次の問題でも利用します。\n\n### 証明の流れとLeanの対応\n1. 現在のゴールに対応する証明操作を行う。 g b を原像の候補にします。 Lean：`refine ⟨g b, ?_⟩`\n2. 結論を導く定理の前提を新たな目標とする。 g を適用した値の等号に帰着します。 Lean：`apply hg`\n3. 得られた証明を現在の結論に適用する。 外側の計算規則を使います。 Lean：`exact TextII.sbOutside f g (g b) hb`"
