import Game.Topics.Relations

World "Relations"
Level 5
Title "命題関数から順序対の集合へ"

Introduction "
`TextII.setOfRelation R` は、関係 R を満たす順序対を集めた集合です。組 `(a, b)` の第一成分と第二成分を順に R に渡すと、どんな命題になりますか。
"

/-- 命題関数から順序対の集合へ。 -/
Statement {α β : Type*} (R : α → β → Prop) (a : α) (b : β) : (a, b) ∈ TextII.setOfRelation R ↔ R a b := by
  Hint "組の成分を取り出すと、左右の命題は定義だけで一致するでしょうか。"
  Hint (hidden := true) "入力例　`rfl`"
  rfl

NewDefinition TextII.setOfRelation

Conclusion "
### 紙の証明
`TextII.setOfRelation R` への所属条件は、組の二成分が R を満たすことです。`(a, b)` の成分は順に a と b なので、条件はちょうど `R a b` です。両辺は定義から一致します。
"
