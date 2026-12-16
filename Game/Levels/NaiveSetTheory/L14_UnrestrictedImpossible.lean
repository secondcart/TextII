import Game.Topics.NaiveSetTheory

open Set

World "NaiveSetTheory"
Level 14
Title "無制限な内包原理は成立しない"

Introduction "
この問題は本来説明問題です。ここではその答えを命題として証明します。否定すべきなのは論理そのものではなく、任意の条件から集合が存在するという仮定です。
"

/-- 無制限な内包原理は成立しない。 -/
Statement {U : Type*} (E : U → U → Prop) : ¬ TextII.Unrestricted E := by
  Hint (strict := true) "無制限な内包原理を仮定します。"
  Hint (hidden := true) (strict := true) "入力例　`intro h`"
  intro h
  Hint (strict := true) "自己所属しないという条件を選ぶと Russell の対象が存在するはずです。"
  Hint (hidden := true) (strict := true) "入力例　`have hex : ∃ R : {U}, TextII.RussellSpec {E} R := TextII.unrestrictedGivesRussell {E} {h}`"
  have hex : ∃ R : U, TextII.RussellSpec E R := TextII.unrestrictedGivesRussell E h
  Hint (strict := true) "その存在は先ほど否定しました。"
  Hint (hidden := true) (strict := true) "入力例　`exact TextII.noRussellObject {E} {hex}`"
  exact TextII.noRussellObject E hex

NewTheorem TextII.noRussellObject TextII.unrestrictedGivesRussell

Conclusion "
### 紙の証明
無制限に集合を作れるなら、自分自身に属さないものだけを集めた R が存在する。R 自身を代入すると、R は自分自身に属するとき、かつそのときに限り自分自身に属さないことになり、矛盾する。
"
