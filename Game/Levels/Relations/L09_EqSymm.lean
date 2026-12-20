import Game.Topics.Relations

World "Relations"
Level 9
Title "等号の対称性"

Introduction "
`TextII.RelSymm R` は、`R a b` から `R b a` が従うという性質です。通常の Lean では、等号 `hab : a = b` の向きを `hab.symm`（`Eq.symm hab`）で逆にできます。ゲームでは既習の `rw` で等号の左右をそろえてみましょう。
"

/-- 等号の対称性。 -/
Statement {α : Type*} : TextII.RelSymm (fun a b : α => a = b) := by
  Hint "対称性の定義を展開します。"
  Hint (hidden := true) "入力例　`unfold TextII.RelSymm`"
  unfold TextII.RelSymm
  Hint "任意の a,b と等号 hab を導入します。"
  Hint (hidden := true) "入力例　`intro a b hab`"
  intro a b hab
  Hint "{hab} で {a} を {b} に書き換えれば {b} = {b} になります。"
  Hint (hidden := true) "入力例　`rw [{hab}]`"
  rw [hab]

NewDefinition TextII.RelSymm

Conclusion "
### 証明を振り返る
a = b という等式の左右を交換すれば b = a です。元の組を逆にしても関係が成り立つので、等号は対称的です。
"
