import Game.Topics.Relations

World "Relations"
Level 9
Title "等号の対称性"

Introduction "RelSymm R は R a b なら R b a が成立することです。等号の向きを逆にする hab.symm は Eq.symm hab と同じ意味です。"

/-- 等号の対称性。表示された命題を証明してください。 -/
Statement {α : Type*} : TextII.RelSymm (fun a b : α => a = b) := by
  Hint "対称性の定義を展開します。"
  unfold TextII.RelSymm
  Hint "任意の a,b と等号 hab を導入します。"
  intro a b hab
  Hint "hab で a を b に書き換えれば b = b になります。"
  rw [hab]

NewDefinition TextII.RelSymm

Conclusion "対称性は関係の向きを交換できる性質です。"
