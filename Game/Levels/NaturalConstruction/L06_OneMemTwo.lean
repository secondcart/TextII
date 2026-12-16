import Game.Topics.NaturalConstruction

open Set

World "NaturalConstruction"
Level 6
Title "演習25.1(2)-A：1 は2の元"

Introduction "演習25.1(2)-A：1 は2の元。仮定と証明目標を確認しましょう。"

/-- 演習25.1(2)-A：1 は2の元。 -/
Statement {U : Type*} (E : U → U → Prop) (z : U) (s : U → U) (hs : TextII.SuccMapSpec E s) : E (TextII.oneOf z s) (TextII.twoOf z s) := by
  Hint "2 は1の後者です。"
  Hint (hidden := true) "入力例：`change E (TextII.oneOf z s) (s (TextII.oneOf z s))`。変数名は画面に合わせてください。"
  change E (TextII.oneOf z s) (s (TextII.oneOf z s))
  Hint "集合自身はその後者に属します。"
  Hint (hidden := true) "入力例：`exact TextII.selfMemSucc E s hs (TextII.oneOf z s)`。変数名は画面に合わせてください。"
  exact TextII.selfMemSucc E s hs (TextII.oneOf z s)

NewTheorem TextII.memThree

Conclusion "演習25.1(2)-A：1 は2の元を証明できました。\n\n### 証明の流れとLeanの対応\n1. 定義上等しい具体的な式に読み替える。 2 は1の後者です。 Lean：`change E (TextII.oneOf z s) (s (TextII.oneOf z s))`\n2. 得られた証明を現在の結論に適用する。 集合自身はその後者に属します。 Lean：`exact TextII.selfMemSucc E s hs (TextII.oneOf z s)`"
