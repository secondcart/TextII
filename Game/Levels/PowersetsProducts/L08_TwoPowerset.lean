import Game.Topics.PowersetsProducts

World "PowersetsProducts"
Level 8
Title "二つの元を持つ集合の冪集合"

Introduction "
TextII.two は自然数 1 と 2 からなる Finset です。空集合、二つの一点集合、集合自身の四つが部分集合です。
"

/-- 二つの元を持つ集合の冪集合。 -/
Statement : TextII.two.powerset = ({∅, {1}, {2}, {1, 2}} : Finset (Finset ℕ)) := by
  Hint (strict := true) "具体的な有限集合どうしの等号です。全ての部分集合が一致することを計算します。"
  Hint (hidden := true) (strict := true) "入力例　`decide`"
  decide

NewDefinition TextII.two Finset.powerset

Conclusion "
### 証明を振り返る
1 と 2 をそれぞれ入れるかどうかで部分集合が決まります。どちらも入れない場合と両方を入れる場合も含めて四通りです。
"
