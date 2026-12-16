import Game.Topics.NaiveSetTheory

open Set

World "NaiveSetTheory"
Level 10
Title "Russellの条件に自分自身を代入する"

Introduction "E x y は抽象的な所属関係です。RussellSpec は満たすべき条件を表すだけで、そのような R の存在を認めてはいません。"

/-- Russellの条件に自分自身を代入する。 -/
Statement {U : Type*} (E : U → U → Prop) (R : U) (hR : TextII.RussellSpec E R) : E R R ↔ ¬ E R R := by
  Hint "全称量化された条件に R 自身を代入します。"
  Hint (hidden := true) "入力例：`exact hR R`。変数名は画面に合わせてください。"
  exact hR R

NewDefinition TextII.RussellSpec

Conclusion "Russellの条件に自分自身を代入するを証明できました。\n\n### 証明の流れとLeanの対応\n1. 得られた証明を現在の結論に適用する。 全称量化された条件に R 自身を代入します。 Lean：`exact hR R`"
