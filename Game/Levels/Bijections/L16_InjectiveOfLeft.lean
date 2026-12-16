import Game.Topics.Bijections

World "Bijections"
Level 16
Title "左逆写像があれば単射"

Introduction "左逆写像の条件は任意の x について g (f x) = x です。講座の calc を一手ずつの書き換えに直しています。"

/-- 左逆写像があれば単射。 -/
Statement {α β : Type*} {f : α → β} {g : β → α} (hl : Function.LeftInverse g f) : Function.Injective f := by
  Hint "任意の入力 a, b と出力の等号を仮定します。"
  Hint (hidden := true) "入力例：`intro a b hab`。変数名は画面に合わせてください。"
  intro a b hab
  Hint (strict := true) "等号の両辺に g を適用します。"
  Hint (hidden := true) "入力例：`have heq : g (f a) = g (f b) := congrArg g hab`。変数名は画面に合わせてください。"
  have heq : g (f a) = g (f b) := congrArg g hab
  Hint "左逆写像の条件で両辺を元の入力に戻します。"
  Hint (hidden := true) "入力例：`rw [hl a, hl b] at heq`。変数名は画面に合わせてください。"
  rw [hl a, hl b] at heq
  Hint "得られた a = b が目標です。"
  Hint (hidden := true) "入力例：`exact heq`。変数名は画面に合わせてください。"
  exact heq

NewDefinition Function.LeftInverse
NewTheorem TextII.inverseLeft

Conclusion "左逆写像が存在すれば単射性が従います。\n\n### 証明の流れとLeanの対応\n1. 仮定を置くか、任意の対象を固定する。 任意の入力 a, b と出力の等号を仮定します。 Lean：`intro a b hab`\n2. 後で利用する中間結果を証明する。 等号の両辺に g を適用します。 Lean：`have heq : g (f a) = g (f b) := congrArg g hab`\n3. 等式または同値を用いて書き換える。 左逆写像の条件で両辺を元の入力に戻します。 Lean：`rw [hl a, hl b] at heq`\n4. 得られた証明を現在の結論に適用する。 得られた a = b が目標です。 Lean：`exact heq`"
