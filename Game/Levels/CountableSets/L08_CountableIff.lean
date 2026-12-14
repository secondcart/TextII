import Game.Topics.CountableSets

open Set

World "CountableSets"
Level 8
Title "教科書の可算性との整合性"

Introduction "教科書の可算性との整合性。各段階で仮定とゴールの対応を確認しましょう。"

/-- 教科書の可算性との整合性。 -/
Statement (α : Type*) : Countable α ↔ Finite α ∨ TextII.CountablyInfinite α := by
  Hint "同値の二方向を証明します。"
  constructor
  Hint "可算性を仮定します。"
  intro hc
  Hint "可算性を局所型クラスとして利用します。"
  letI : Countable α := hc
  Hint "有限か無限かで分けます。"
  rcases finite_or_infinite α with hf | hi
  Hint "有限の場合は左の選言です。"
  left
  Hint "有限性は仮定そのものです。"
  exact hf
  Hint "無限の場合は可算無限性を示します。"
  right
  Hint "無限性を局所型クラスに登録します。"
  letI : Infinite α := hi
  Hint "可算かつ無限の結果を利用します。"
  exact TextII.countablyInfiniteOfCountable α
  Hint "逆方向では選言を仮定します。"
  intro h
  Hint "有限または可算無限に分けます。"
  rcases h with hf | hi
  Hint "有限性を局所型クラスに登録します。"
  letI : Finite α := hf
  Hint "有限型は可算であるインスタンスを探します。"
  infer_instance
  Hint "可算無限なら可算です。"
  exact TextII.countablyInfiniteCountable α hi

NewTheorem finite_or_infinite TextII.countablyInfiniteCountable

Conclusion "証明完了。ここで確認した内容を次の問題でも利用します。"
