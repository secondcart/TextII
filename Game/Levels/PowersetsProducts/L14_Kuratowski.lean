import Game.Topics.PowersetsProducts

World "PowersetsProducts"
Level 14
Title "補足：Kuratowski の構成と第一成分"

Introduction "TextII.kuratowski a b は a の一点集合と a,b の集合を元とする集合です。通常の Prod とは別の構成です。ここでは完全な特徴付けではなく、第一成分 a が外側の集合のどの元にも属することを示します。"

/-- 補足：Kuratowski の構成と第一成分。表示された命題を証明してください。 -/
Statement {α : Type*} (a b : α) (S : Set α) (hS : S ∈ TextII.kuratowski a b) : a ∈ S := by
  Hint "定義を展開し、S が二つの候補のどちらかであることを表します。"
  Hint (hidden := true) "入力例：`change S = (\\{a} : Set α) ∨ S = (\\{a, b} : Set α) at hS`。変数名は画面に合わせてください。"
  change S = ({a} : Set α) ∨ S = ({a, b} : Set α) at hS
  Hint "S が a の一点集合の場合と a,b の集合の場合に分けます。"
  Hint (hidden := true) "入力例：`rcases hS with h1 | h2`。変数名は画面に合わせてください。"
  rcases hS with h1 | h2
  Hint "最初の場合は S を a の一点集合に置き換えます。"
  Hint (hidden := true) "入力例：`subst S`。変数名は画面に合わせてください。"
  subst S
  Hint "a は a だけからなる集合に属します。"
  Hint (hidden := true) "入力例：`exact Set.mem_singleton_iff.mpr rfl`。変数名は画面に合わせてください。"
  exact Set.mem_singleton_iff.mpr rfl
  Hint "次の場合は S を a,b の集合に置き換えます。"
  Hint (hidden := true) "入力例：`subst S`。変数名は画面に合わせてください。"
  subst S
  Hint "二元の列挙集合への所属を選言に展開します。"
  Hint (hidden := true) "入力例：`change a = a ∨ a = b`。変数名は画面に合わせてください。"
  change a = a ∨ a = b
  Hint "a = a を示せば十分です。"
  Hint (hidden := true) "入力例：`left`。変数名は画面に合わせてください。"
  left
  Hint "反射律で証明します。"
  Hint (hidden := true) "入力例：`rfl`。変数名は画面に合わせてください。"
  rfl

NewDefinition TextII.kuratowski

Conclusion "a = b でも成立します。この問題は Kuratowski の完全な順序対の等号定理ではありません。\n\n### 証明の流れとLeanの対応\n1. 定義上等しい具体的な式に読み替える。 定義を展開し、S が二つの候補のどちらかであることを表します。 Lean：`change S = ({a} : Set α) ∨ S = ({a, b} : Set α) at hS`\n2. 仮定を分解し、必要な証人や条件を取り出す。 S が a の一点集合の場合と a,b の集合の場合に分けます。 Lean：`rcases hS with h1 | h2`\n3. 等しい対象を置き換える。 最初の場合は S を a の一点集合に置き換えます。 Lean：`subst S`\n4. 得られた証明を現在の結論に適用する。 a は a だけからなる集合に属します。 Lean：`exact Set.mem_singleton_iff.mpr rfl`\n5. 等しい対象を置き換える。 次の場合は S を a,b の集合に置き換えます。 Lean：`subst S`\n6. 定義上等しい具体的な式に読み替える。 二元の列挙集合への所属を選言に展開します。 Lean：`change a = a ∨ a = b`\n7. 選言の左側を示す。 a = a を示せば十分です。 Lean：`left`\n8. 両辺が定義上等しいことを確認する。 反射律で証明します。 Lean：`rfl`"
