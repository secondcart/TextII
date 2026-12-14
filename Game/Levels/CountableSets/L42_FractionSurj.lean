import Game.Topics.CountableSets

open Set

World "CountableSets"
Level 42
Title "符号付き分数写像は全射"

Introduction "符号付き分数写像は全射。各段階で仮定とゴールの対応を確認しましょう。"

/-- 符号付き分数写像は全射。 -/
Statement : Function.Surjective TextII.fraction := by
  Hint "任意の有理数を取ります。"
  intro r
  Hint "分子と正の分母を証人として選びます。"
  refine ⟨(r.num, ⟨r.den, r.den_pos⟩), ?_⟩
  Hint "分数表示を復元します。"
  exact Rat.num_div_den r

NewDefinition TextII.fraction
NewTheorem TextII.positiveRationalsCountable

Conclusion "証明完了。ここで確認した内容を次の問題でも利用します。"
