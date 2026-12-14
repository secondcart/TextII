import Game.Topics.CountableSets

open Set

World "CountableSets"
Level 53
Title "任意演習19.9-B：すべての分母の和集合"

Introduction "任意演習19.9-B：すべての分母の和集合。各段階で仮定とゴールの対応を確認しましょう。"

/-- 任意演習19.9-B：すべての分母の和集合。 -/
Statement : (⋃ q : TextII.PosNat, TextII.denominatorRow q) = Set.univ := by
  Hint "集合の等号を所属条件の同値に帰着します。"
  apply Set.ext
  Hint "任意の有理数を取ります。"
  intro r
  Hint "二方向を証明します。"
  constructor
  Hint "和集合に属すると仮定します。"
  intro hr
  Hint "すべての有理数は全体集合に属します。"
  exact Set.mem_univ r
  Hint "全体集合の元を取ります。"
  intro hr
  Hint "所属する分母を一つ選びます。"
  apply Set.mem_iUnion.mpr
  Hint "正の分母と分子を証人に選びます。"
  exact ⟨⟨r.den, r.den_pos⟩, ⟨r.num, Rat.num_div_den r⟩⟩

NewTheorem TextII.denominatorRowCountable

Conclusion "証明完了。ここで確認した内容を次の問題でも利用します。"
