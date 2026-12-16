import Game.Topics.FiniteInfinite

World "FiniteInfinite"
Level 8
Title "対応する元を除く：全単射の構成"

Introduction "removePair は順方向と逆方向の写像を部分型に制限し、両側の逆写像条件を Subtype.ext と元の全単射から証明した構造です。定義は補助教材にも収録します。"

/-- 対応する元を除く：全単射の構成。 -/
Statement {α β : Type*} (e : α ≃ β) (p : α) (x : {x : α // x ≠ p}) : (TextII.removePair e p x).val = e x.val := by
  Hint "removePair の順方向の写像は元の e の制限です。"
  Hint (hidden := true) "入力例：`rfl`。変数名は画面に合わせてください。"
  rfl

NewDefinition TextII.removePair
NewTheorem TextII.removeBackward

Conclusion "値の条件を保ちながら全単射を制限しました。\n\n### 証明の流れとLeanの対応\n1. 両辺が定義上等しいことを確認する。 removePair の順方向の写像は元の e の制限です。 Lean：`rfl`"
