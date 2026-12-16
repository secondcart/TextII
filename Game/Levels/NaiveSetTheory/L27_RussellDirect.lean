import Game.Topics.NaiveSetTheory

open Set

World "NaiveSetTheory"
Level 27
Title "補充演習C：Russellの逆理を直接証明する"

Introduction "
全対象を含む集合が存在すれば、その内部に範囲を限っても、あらゆる対象を調べられます。自分自身を含まないものだけを残すと何が起きるでしょうか。

途中で `E R R ↔ ¬E R R` が分かると、どの条件に使えるでしょうか。
"

/-- 補充演習C：Russellの逆理を直接証明する。 -/
Statement {U : Type*} (E : U → U → Prop) (R : U) (hR : TextII.RussellSpec E R) : False := by
  Hint (strict := true) "{R} 自身を全称命題に代入します。途中で使う `{E} {R} {R} ↔ ¬{E} {R} {R}` を先に示しましょう。"
  Hint (hidden := true) (strict := true) "入力例　`have hi : {E} {R} {R} ↔ ¬ {E} {R} {R} := {hR} {R}`"
  have hi : E R R ↔ ¬ E R R := hR R
  Hint (strict := true) "自己所属 hp を仮定すると同値の順方向から否定が得られ、hp と矛盾します。関数として否定の証明を作ります。"
  Hint (hidden := true) (strict := true) "入力例　`have hn : ¬ {E} {R} {R} := fun hp => ({hi}.mp hp) hp`"
  have hn : ¬ E R R := fun hp => (hi.mp hp) hp
  Hint (strict := true) "同値の逆方向で自己所属が得られます。途中で使う `{E} {R} {R}` を先に示しましょう。"
  Hint (hidden := true) (strict := true) "入力例　`have hp : {E} {R} {R} := {hi}.mpr {hn}`"
  have hp : E R R := hi.mpr hn
  Hint (strict := true) "自己所属とその否定の矛盾で証明を終えます。"
  Hint (hidden := true) (strict := true) "入力例　`exact {hn} {hp}`"
  exact hn hp

NewTheorem TextII.noUniversalGivenBounded TextII.unrestrictedImpossible TextII.unrestrictedGivesUniversal TextII.boundedRussellNoSelf TextII.boundedRussellMem TextII.restrictSetSubset TextII.russellDirect

Conclusion "
### 紙の証明
仮定に R 自身を代入すると、自己所属とその否定が同値になる。自己所属を仮定して順方向を使うと矛盾し、非所属が分かる。そこで逆方向を使うと自己所属が従い、再び矛盾する。
"
