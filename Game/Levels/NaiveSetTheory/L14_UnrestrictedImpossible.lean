import Game.Topics.NaiveSetTheory

open Set

World "NaiveSetTheory"
Level 14
Title "演習22.1(1)：無制限な内包原理は成立しない"

Introduction "演習22.1(1)は本来説明問題です。ここではその答えを命題として証明します。否定すべきなのは論理そのものではなく、任意の条件から集合が存在するという仮定です。"

/-- 演習22.1(1)：無制限な内包原理は成立しない。 -/
Statement {U : Type*} (E : U → U → Prop) : ¬ TextII.Unrestricted E := by
  Hint "無制限な内包原理を仮定します。"
  intro h
  Hint "自己所属しないという条件を選ぶと Russell の対象が存在するはずです。"
  have hex : ∃ R : U, TextII.RussellSpec E R := TextII.unrestrictedGivesRussell E h
  Hint "その存在は先ほど否定しました。"
  exact TextII.noRussellObject E hex

NewTheorem TextII.noRussellObject TextII.unrestrictedGivesRussell

Conclusion "条件を記述できることと、その条件を満たす集合が存在することは別です。無制限な内包原理が矛盾の原因です。"
