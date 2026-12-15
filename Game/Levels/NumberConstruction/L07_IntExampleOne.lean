import Game.Topics.NumberConstruction

open Set

World "NumberConstruction"
Level 7
Title "演習26.3(1)-A：整数2の二つの表現"

Introduction "演習26.3(1)-A：整数2の二つの表現。定義と既習の定理を一つずつ使いましょう。"

/-- 演習26.3(1)-A：整数2の二つの表現。 -/
Statement : TextII.mkInt (3, 1) = TextII.mkInt (5, 3) := by
  Hint "代表元の同値性に帰着します。"
  apply TextII.intMkEqOfRel
  Hint "既に証明した具体例を使います。"
  exact TextII.intPairExample

NewTheorem TextII.intRelOfMkEq

Conclusion "この問題をクリアしました。次の問題へ進みましょう。"
