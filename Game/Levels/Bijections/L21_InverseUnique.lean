import Game.Topics.Bijections

World "Bijections"
Level 21
Title "定理14.3：逆写像の一意性"

Introduction "左逆写像 g と右逆写像 h があれば、その二つは等しくなります。講座の合成による calc 証明と同じ推論を、点ごとの等式で行います。"

/-- 定理14.3：逆写像の一意性。 -/
Statement {α β : Type*} (f : α → β) (g h : β → α) (hg : g ∘ f = id) (hh : f ∘ h = id) : g = h := by
  Hint "任意の y について g y = h y を証明します。"
  Hint (hidden := true) "入力例：`funext y`。変数名は画面に合わせてください。"
  funext y
  Hint (strict := true) "g が左逆写像であることを取り出します。"
  Hint (hidden := true) "入力例：`have hl : Function.LeftInverse g f := TextII.leftFromComp hg`。変数名は画面に合わせてください。"
  have hl : Function.LeftInverse g f := TextII.leftFromComp hg
  Hint (strict := true) "h が右逆写像であることを取り出します。"
  Hint (hidden := true) "入力例：`have hr : Function.RightInverse h f := TextII.rightFromComp hh`。変数名は画面に合わせてください。"
  have hr : Function.RightInverse h f := TextII.rightFromComp hh
  Hint (strict := true) "左逆の条件を入力 h y に適用します。"
  Hint (hidden := true) "入力例：`have heq : g (f (h y)) = h y := hl (h y)`。変数名は画面に合わせてください。"
  have heq : g (f (h y)) = h y := hl (h y)
  Hint "f (h y) を y に書き換えます。"
  Hint (hidden := true) "入力例：`rw [hr y] at heq`。変数名は画面に合わせてください。"
  rw [hr y] at heq
  Hint "g y = h y が得られました。"
  Hint (hidden := true) "入力例：`exact heq`。変数名は画面に合わせてください。"
  exact heq

NewTheorem TextII.bijectiveIffInverse

Conclusion "逆写像は存在すれば一意です。\n\n### 証明の流れとLeanの対応\n1. 任意の入力での値の一致を示す。 任意の y について g y = h y を証明します。 Lean：`funext y`\n2. 後で利用する中間結果を証明する。 g が左逆写像であることを取り出します。 Lean：`have hl : Function.LeftInverse g f := TextII.leftFromComp hg`\n3. 後で利用する中間結果を証明する。 h が右逆写像であることを取り出します。 Lean：`have hr : Function.RightInverse h f := TextII.rightFromComp hh`\n4. 後で利用する中間結果を証明する。 左逆の条件を入力 h y に適用します。 Lean：`have heq : g (f (h y)) = h y := hl (h y)`\n5. 等式または同値を用いて書き換える。 f (h y) を y に書き換えます。 Lean：`rw [hr y] at heq`\n6. 得られた証明を現在の結論に適用する。 g y = h y が得られました。 Lean：`exact heq`"
