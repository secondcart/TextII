import Game.Topics.ImagesPreimages

open Set

World "ImagesPreimages"
Level 6
Title "準備：非負の二数の積"

Introduction "平方の大小を示す際、差を積に分解して符号を調べます。"

/-- 準備：非負の二数の積。 -/
Statement (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) : 0 ≤ a * b := by
  Hint "非負の二数の積は非負です。mul_nonneg に二つの非負性を渡します。"
  Hint (hidden := true) "入力例：`exact mul_nonneg ha hb`。変数名は画面に合わせてください。"
  exact mul_nonneg ha hb

NewTheorem mul_nonneg

Conclusion "非負性の補助定理を準備しました。\n\n### 証明の流れとLeanの対応\n1. 得られた証明を現在の結論に適用する。 非負の二数の積は非負です。mul_nonneg に二つの非負性を渡します。 Lean：`exact mul_nonneg ha hb`"
