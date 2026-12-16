import Game.Topics.CountableSets

open Set

World "CountableSets"
Level 53
Title "任意演習19.9-B：すべての分母の和集合"

Introduction "任意演習19.9-B：すべての分母の和集合。各段階で仮定とゴールの対応を確認しましょう。"

/-- 任意演習19.9-B：すべての分母の和集合。 -/
Statement : (⋃ q : TextII.PosNat, TextII.denominatorRow q) = Set.univ := by
  Hint "集合の等号を所属条件の同値に帰着します。"
  Hint (hidden := true) "入力例：`apply Set.ext`。変数名は画面に合わせてください。"
  apply Set.ext
  Hint "任意の有理数を取ります。"
  Hint (hidden := true) "入力例：`intro r`。変数名は画面に合わせてください。"
  intro r
  Hint "二方向を証明します。"
  Hint (hidden := true) "入力例：`constructor`。変数名は画面に合わせてください。"
  constructor
  Hint "和集合に属すると仮定します。"
  Hint (hidden := true) "入力例：`intro hr`。変数名は画面に合わせてください。"
  intro hr
  Hint "すべての有理数は全体集合に属します。"
  Hint (hidden := true) "入力例：`exact Set.mem_univ r`。変数名は画面に合わせてください。"
  exact Set.mem_univ r
  Hint "全体集合の元を取ります。"
  Hint (hidden := true) "入力例：`intro hr`。変数名は画面に合わせてください。"
  intro hr
  Hint "所属する分母を一つ選びます。"
  Hint (hidden := true) "入力例：`apply Set.mem_iUnion.mpr`。変数名は画面に合わせてください。"
  apply Set.mem_iUnion.mpr
  Hint "正の分母と分子を証人に選びます。"
  Hint (hidden := true) "入力例：`exact ⟨⟨r.den, r.den_pos⟩, ⟨r.num, Rat.num_div_den r⟩⟩`。変数名は画面に合わせてください。"
  exact ⟨⟨r.den, r.den_pos⟩, ⟨r.num, Rat.num_div_den r⟩⟩

NewTheorem TextII.denominatorRowCountable

Conclusion "証明完了。ここで確認した内容を次の問題でも利用します。\n\n### 証明の流れとLeanの対応\n1. 結論を導く定理の前提を新たな目標とする。 集合の等号を所属条件の同値に帰着します。 Lean：`apply Set.ext`\n2. 仮定を置くか、任意の対象を固定する。 任意の有理数を取ります。 Lean：`intro r`\n3. 結論を構成する条件を個別に示す。 二方向を証明します。 Lean：`constructor`\n4. 仮定を置くか、任意の対象を固定する。 和集合に属すると仮定します。 Lean：`intro hr`\n5. 得られた証明を現在の結論に適用する。 すべての有理数は全体集合に属します。 Lean：`exact Set.mem_univ r`\n6. 仮定を置くか、任意の対象を固定する。 全体集合の元を取ります。 Lean：`intro hr`\n7. 結論を導く定理の前提を新たな目標とする。 所属する分母を一つ選びます。 Lean：`apply Set.mem_iUnion.mpr`\n8. 得られた証明を現在の結論に適用する。 正の分母と分子を証人に選びます。 Lean：`exact ⟨⟨r.den, r.den_pos⟩, ⟨r.num, Rat.num_div_den r⟩⟩`"
