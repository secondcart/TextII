import Game.Topics.NaiveSetTheory

open Set

World "NaiveSetTheory"
Level 10
Title "Russellの条件に自分自身を代入する"

Introduction "E x y は抽象的な所属関係です。RussellSpec は満たすべき条件を表すだけで、そのような R の存在を認めてはいません。"

/-- Russellの条件に自分自身を代入する。 -/
Statement {U : Type*} (E : U → U → Prop) (R : U) (hR : TextII.RussellSpec E R) : E R R ↔ ¬ E R R := by
  Hint "全称量化された条件に R 自身を代入します。"
  exact hR R

NewDefinition TextII.RussellSpec

Conclusion "Russellの条件に自分自身を代入するを証明できました。"
