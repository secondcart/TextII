import Game.Topics.CardinalityBijections

open Set

World "CardinalityBijections"
Level 17
Title "単射性の準備：両方とも中側"

Introduction "両方が A* の中にある場合、f の単射性で入力を区別できます。"

/-- 単射性の準備：両方とも中側。 -/
Statement {α β : Type*} (f : α → β) (g : β → α) (hf : Function.Injective f) (a b : α) (ha : a ∈ TextII.sbStar f g) (hb : b ∈ TextII.sbStar f g) (heq : TextII.sbMap f g a = TextII.sbMap f g b) : a = b := by
  Hint "二つの値を f の値に書き換えます。"
  Hint (hidden := true) "入力例：`rw [TextII.sbInside f g a ha, TextII.sbInside f g b hb] at heq`。変数名は画面に合わせてください。"
  rw [TextII.sbInside f g a ha, TextII.sbInside f g b hb] at heq
  Hint "f の単射性を適用します。"
  Hint (hidden := true) "入力例：`exact hf heq`。変数名は画面に合わせてください。"
  exact hf heq

NewTheorem TextII.sbOutside

Conclusion "ここで証明した内容を次の問題でも利用します。\n\n### 証明の流れとLeanの対応\n1. 等式または同値を用いて書き換える。 二つの値を f の値に書き換えます。 Lean：`rw [TextII.sbInside f g a ha, TextII.sbInside f g b hb] at heq`\n2. 得られた証明を現在の結論に適用する。 f の単射性を適用します。 Lean：`exact hf heq`"
