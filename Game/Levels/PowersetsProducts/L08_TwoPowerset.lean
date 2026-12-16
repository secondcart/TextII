import Game.Topics.PowersetsProducts

World "PowersetsProducts"
Level 8
Title "二つの元を持つ集合の冪集合"

Introduction "TextII.two は自然数 1 と 2 からなる Finset です。空集合、二つの一点集合、集合自身の四つが部分集合です。"

/-- 二つの元を持つ集合の冪集合。表示された命題を証明してください。 -/
Statement : TextII.two.powerset = ({∅, {1}, {2}, {1, 2}} : Finset (Finset ℕ)) := by
  Hint "具体的な有限集合どうしの等号です。 で全ての部分集合が一致することを計算します。"
  Hint (hidden := true) "具体的な有限集合どうしの等号です。`decide` で全ての部分集合が一致することを計算します。"
  decide

NewDefinition TextII.two Finset.powerset

Conclusion "冪集合の型は Finset (Finset ℕ) です。\n\n### 証明の流れとLeanの対応\n1. 決定可能な命題を計算で確認する。 Lean：`decide`"
