import Game.Topics.NaiveSetTheory

open Set

World "NaiveSetTheory"
Level 14
Title "演習22.1(1)：無制限な内包原理は成立しない"

Introduction "演習22.1(1)は本来説明問題です。ここではその答えを命題として証明します。否定すべきなのは論理そのものではなく、任意の条件から集合が存在するという仮定です。"

/-- 演習22.1(1)：無制限な内包原理は成立しない。 -/
Statement {U : Type*} (E : U → U → Prop) : ¬ TextII.Unrestricted E := by
  Hint "無制限な内包原理を仮定します。"
  Hint (hidden := true) "入力例：`intro h`。変数名は画面に合わせてください。"
  intro h
  Hint (strict := true) "自己所属しないという条件を選ぶと Russell の対象が存在するはずです。"
  Hint (hidden := true) "入力例：`have hex : ∃ R : U, TextII.RussellSpec E R := TextII.unrestrictedGivesRussell E h`。変数名は画面に合わせてください。"
  have hex : ∃ R : U, TextII.RussellSpec E R := TextII.unrestrictedGivesRussell E h
  Hint "その存在は先ほど否定しました。"
  Hint (hidden := true) "入力例：`exact TextII.noRussellObject E hex`。変数名は画面に合わせてください。"
  exact TextII.noRussellObject E hex

NewTheorem TextII.noRussellObject TextII.unrestrictedGivesRussell

Conclusion "条件を記述できることと、その条件を満たす集合が存在することは別です。無制限な内包原理が矛盾の原因です。\n\n### 証明の流れとLeanの対応\n1. 仮定を置くか、任意の対象を固定する。 無制限な内包原理を仮定します。 Lean：`intro h`\n2. 後で利用する中間結果を証明する。 自己所属しないという条件を選ぶと Russell の対象が存在するはずです。 Lean：`have hex : ∃ R : U, TextII.RussellSpec E R := TextII.unrestrictedGivesRussell E h`\n3. 得られた証明を現在の結論に適用する。 その存在は先ほど否定しました。 Lean：`exact TextII.noRussellObject E hex`"
