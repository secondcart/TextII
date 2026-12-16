import Game.Topics.NaiveSetTheory

open Set

World "NaiveSetTheory"
Level 11
Title "Russellの逆理：仮定から矛盾"

Introduction "
ここで E x y は、同じ型の二つの対象の間の「x は y の元」を表す関係です。すべての条件から自由に集合を作れるなら、「自分自身に属さない」という条件にも使えるはずです。

途中で `E R R ↔ ¬E R R` が分かると、どの条件に使えるでしょうか。
"

/-- Russellの逆理：仮定から矛盾。 -/
Statement {U : Type*} (E : U → U → Prop) (R : U) (hR : TextII.RussellSpec E R) : False := by
  Hint (strict := true) "前問で得た自己所属とその否定の同値を取り出します。"
  Hint (hidden := true) (strict := true) "入力例　`have h : {E} {R} {R} ↔ ¬ {E} {R} {R} := TextII.russellSelf {E} {R} {hR}`"
  have h : E R R ↔ ¬ E R R := TextII.russellSelf E R hR
  Hint (strict := true) "第21ワールドの論理的補題を適用します。"
  Hint (hidden := true) (strict := true) "入力例　`exact TextII.cantorNotIffNot ({E} {R} {R}) {h}`"
  exact TextII.cantorNotIffNot (E R R) h

NewTheorem TextII.russellSelf

Conclusion "
### 証明を振り返る
自己所属を仮定すれば条件の順方向から矛盾し、自己所属を否定すれば逆方向から自己所属が戻ります。どちらでも仮定は維持できません。
"
