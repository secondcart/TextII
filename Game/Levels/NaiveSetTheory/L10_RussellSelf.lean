import Game.Topics.NaiveSetTheory

open Set

World "NaiveSetTheory"
Level 10
Title "Russell の条件に R 自身を代入する"

Introduction "
「自分自身に属さないもの」を集めた対象 `R` があるとしたら、`R` 自身はどうなるでしょうか。

ここからは `E : U → U → Prop` を使い、`E x y` を「`x` は `y` の元」と読みます。両方が同じ型 `U` なので、`E x x` と書けます。`TextII.RussellSpec E R` は `∀ x, E x R ↔ ¬ E x x` という条件を表すだけで、`R` の存在は保証しません。
"

/-- Russell の条件に R 自身を代入する。 -/
Statement {U : Type*} (E : U → U → Prop) (R : U) (hR : TextII.RussellSpec E R) : E R R ↔ ¬ E R R := by
  Hint "`{hR}` はすべての対象についての同値です。左右が同じ自己所属について語るように、どの対象を渡しますか。"
  Hint (hidden := true) "入力例　`exact {hR} {R}`"
  exact hR R

NewDefinition TextII.RussellSpec

NewTheorem TextII.russellSelf
DisabledTheorem TextII.russellSelf

Conclusion "
### 証明を振り返る
`hR R` の左辺は `E R R`、右辺は `¬ E R R` です。仮定からこの同値を取り出すのに、自己所属が真か偽かを決める必要はありません。排中律は使いません。
"
