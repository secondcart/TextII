import Game.Topics.PowersetsProducts

World "PowersetsProducts"
Level 14
Title "補足：Kuratowski の構成と第一成分"

Introduction "TextII.kuratowski a b は a の一点集合と a,b の集合を元とする集合です。通常の Prod とは別の構成です。ここでは完全な特徴付けではなく、第一成分 a が外側の集合のどの元にも属することを示します。"

/-- 補足：Kuratowski の構成と第一成分。表示された命題を証明してください。 -/
Statement {α : Type*} (a b : α) (S : Set α) (hS : S ∈ TextII.kuratowski a b) : a ∈ S := by
  Hint "定義を展開し、S が二つの候補のどちらかであることを表します。"
  change S = ({a} : Set α) ∨ S = ({a, b} : Set α) at hS
  Hint "S が a の一点集合の場合と a,b の集合の場合に分けます。"
  rcases hS with h1 | h2
  Hint "最初の場合は S を a の一点集合に置き換えます。"
  subst S
  Hint "a は a だけからなる集合に属します。"
  exact Set.mem_singleton_iff.mpr rfl
  Hint "次の場合は S を a,b の集合に置き換えます。"
  subst S
  Hint "二元の列挙集合への所属を選言に展開します。"
  change a = a ∨ a = b
  Hint "a = a を示せば十分です。"
  left
  Hint "反射律で証明します。"
  rfl

NewDefinition TextII.kuratowski

Conclusion "a = b でも成立します。この問題は Kuratowski の完全な順序対の等号定理ではありません。"
