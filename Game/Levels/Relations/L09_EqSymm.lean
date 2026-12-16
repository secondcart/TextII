import Game.Topics.Relations

World "Relations"
Level 9
Title "等号の対称性"

Introduction "RelSymm R は R a b なら R b a が成立することです。等号の向きを逆にする hab.symm は Eq.symm hab と同じ意味です。"

/-- 等号の対称性。表示された命題を証明してください。 -/
Statement {α : Type*} : TextII.RelSymm (fun a b : α => a = b) := by
  Hint "対称性の定義を展開します。"
  Hint (hidden := true) "入力例：`unfold TextII.RelSymm`。変数名は画面に合わせてください。"
  unfold TextII.RelSymm
  Hint "任意の a,b と等号 hab を導入します。"
  Hint (hidden := true) "入力例：`intro a b hab`。変数名は画面に合わせてください。"
  intro a b hab
  Hint "hab で a を b に書き換えれば b = b になります。"
  Hint (hidden := true) "入力例：`rw [hab]`。変数名は画面に合わせてください。"
  rw [hab]

NewDefinition TextII.RelSymm

Conclusion "対称性は関係の向きを交換できる性質です。\n\n### 証明の流れとLeanの対応\n1. 定義を展開する。 対称性の定義を展開します。 Lean：`unfold TextII.RelSymm`\n2. 仮定を置くか、任意の対象を固定する。 任意の a,b と等号 hab を導入します。 Lean：`intro a b hab`\n3. 等式または同値を用いて書き換える。 hab で a を b に書き換えれば b = b になります。 Lean：`rw [hab]`"
