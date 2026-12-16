import Game.Topics.Relations

World "Relations"
Level 9
Title "等号の対称性"

Introduction "
RelSymm R は R a b なら R b a が成立することです。等号の向きを逆にする hab.symm は Eq.symm hab と同じ意味です。
"

/-- 等号の対称性。 -/
Statement {α : Type*} : TextII.RelSymm (fun a b : α => a = b) := by
  Hint (strict := true) "対称性の定義を展開します。"
  Hint (hidden := true) (strict := true) "入力例　`unfold TextII.RelSymm`"
  unfold TextII.RelSymm
  Hint (strict := true) "任意の a,b と等号 hab を導入します。"
  Hint (hidden := true) (strict := true) "入力例　`intro a b hab`"
  intro a b hab
  Hint (strict := true) "{hab} で {a} を {b} に書き換えれば {b} = {b} になります。"
  Hint (hidden := true) (strict := true) "入力例　`rw [{hab}]`"
  rw [hab]

NewDefinition TextII.RelSymm

Conclusion "
### 証明を振り返る
a = b という等式の左右を交換すれば b = a です。元の組を逆にしても関係が成り立つので、等号は対称的です。
"
