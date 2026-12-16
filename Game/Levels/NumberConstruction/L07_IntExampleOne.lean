import Game.Topics.NumberConstruction

open Set

World "NumberConstruction"
Level 7
Title "演習26.3(1)-A：整数2の二つの表現"

Introduction "演習26.3(1)-A：整数2の二つの表現。定義と既習の定理を一つずつ使いましょう。"

/-- 演習26.3(1)-A：整数2の二つの表現。 -/
Statement : TextII.mkInt (3, 1) = TextII.mkInt (5, 3) := by
  Hint "代表元の同値性に帰着します。"
  Hint (hidden := true) "入力例：`apply TextII.intMkEqOfRel`。変数名は画面に合わせてください。"
  apply TextII.intMkEqOfRel
  Hint "既に証明した具体例を使います。"
  Hint (hidden := true) "入力例：`exact TextII.intPairExample`。変数名は画面に合わせてください。"
  exact TextII.intPairExample

NewTheorem TextII.intRelOfMkEq

Conclusion "この問題をクリアしました。次の問題へ進みましょう。\n\n### 証明の流れとLeanの対応\n1. 結論を導く定理の前提を新たな目標とする。 代表元の同値性に帰着します。 Lean：`apply TextII.intMkEqOfRel`\n2. 得られた証明を現在の結論に適用する。 既に証明した具体例を使います。 Lean：`exact TextII.intPairExample`"
