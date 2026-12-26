import Game.Topics.NaiveSetTheory

open Set

World "NaiveSetTheory"
Level 11
Title "自己所属の同値から矛盾を導く"

Introduction "
第10問の同値は、第21回第5問で否定した `P ↔ ¬ P` と同じ形です。ここでの `P` は何ですか。
"

/-- 自己所属の同値から矛盾を導く。 -/
Statement {U : Type*} (E : U → U → Prop) (R : U) (hR : TextII.RussellSpec E R) : False := by
  Hint (strict := true) "第10問の定理を `{hR}` に使い、自己所属とその否定を結ぶ同値に名前を付けましょう。"
  Hint (hidden := true) (strict := true) "入力例　`have h : {E} {R} {R} ↔ ¬ {E} {R} {R} := TextII.russellSelf {E} {R} {hR}`"
  have h : E R R ↔ ¬ E R R := TextII.russellSelf E R hR
  Hint "第21回第5問で示した `¬ (P ↔ ¬ P)` に、いま得た `{h}` を渡します。"
  Hint (hidden := true) "入力例　`exact TextII.cantorNotIffNot ({E} {R} {R}) {h}`"
  exact TextII.cantorNotIffNot (E R R) h

NewTheorem TextII.russellContradiction
DisabledTheorem TextII.russellContradiction

Conclusion "
### 証明を振り返る
同値の順方向から、自己所属を仮定するとその否定も得られます。これで自己所属を否定できます。逆方向はその否定から自己所属を返すので矛盾します。順に二つの向きを使えば、排中律は要りません。
"
