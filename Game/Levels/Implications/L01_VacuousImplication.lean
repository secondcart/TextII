import Game.Topics.Implications

World "Implications"
Level 1
Title "偽の仮定を持つ含意"

Introduction "
3は4の倍数でも偶数でもありません。それでも「3が4の倍数ならば3は偶数」は真です。仮定が偽なら、その仮定から矛盾を導くことで含意を証明できます。新しい tactic `exfalso` はゴールを False に変更します。
"

/-- 偽の仮定を持つ含意。表示された命題を証明してください。 -/
Statement : (4 : ℤ) ∣ 3 → Even (3 : ℤ) := by
  Hint "含意を証明するため、 で 4 ∣ 3 を仮定します。"
  Hint (hidden := true) "含意を証明するため、`intro h` で 4 ∣ 3 を仮定します。"
  intro h
  Hint "仮定が偽なので、 でゴールを False に変更します。"
  Hint (hidden := true) "仮定が偽なので、`exfalso` でゴールを False に変更します。"
  exfalso
  Hint "具体的な数値を計算する。"
  Hint (hidden := true) "`norm_num at {h}` で仮定 4 ∣ 3 を計算し、矛盾を示します。"
  norm_num at h

NewTactic exfalso

Conclusion "
`exfalso` は新しい仮定を導入しません。既にある偽の仮定から矛盾を示しました。含意全体が真であることと、結論が真であることは別です。
"
