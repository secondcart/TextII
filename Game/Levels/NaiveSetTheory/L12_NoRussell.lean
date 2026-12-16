import Game.Topics.NaiveSetTheory

open Set

World "NaiveSetTheory"
Level 12
Title "Russellの条件を満たす対象は存在しない"

Introduction "
ここで E x y は、同じ型の二つの対象の間の「x は y の元」を表す関係です。すべての条件から自由に集合を作れるなら、「自分自身に属さない」という条件にも使えるはずです。

否定の中身を仮定したとき、どの事実と両立しなくなるかを探してください。
"

/-- Russellの条件を満たす対象は存在しない。 -/
Statement {U : Type*} (E : U → U → Prop) : ¬ ∃ R : U, TextII.RussellSpec E R := by
  Hint (strict := true) "条件を満たす対象が存在すると仮定します。"
  Hint (hidden := true) (strict := true) "入力例　`intro h`"
  intro h
  Hint (strict := true) "証人 R とその満たす条件を取り出します。"
  Hint (hidden := true) (strict := true) "入力例　`rcases {h} with ⟨R, hR⟩`"
  rcases h with ⟨R, hR⟩
  Hint (strict := true) "前問の矛盾を適用します。"
  Hint (hidden := true) (strict := true) "入力例　`exact TextII.russellContradiction {E} {R} {hR}`"
  exact TextII.russellContradiction E R hR

NewTheorem TextII.russellContradiction

Conclusion "
### 証明を振り返る
Russell の条件を満たす対象が一つでも存在すれば、その対象を自身に代入して矛盾が生じます。したがって存在命題全体が否定されます。
"
