import Game.Topics.BasicExercises

open Set

World "BasicExercises"
Level 32
Title "Russell の逆理を二つの場合に分ける"

Introduction "
第31問の対角集合では「自分の行に自分が入るか」を調べました。`E x R` を「`x` は `R` に属する」と読むと、`R` 自身を代入したとき、どんな同値が現れるでしょうか。第22回の不存在定理を使わず、今回は `by_cases` で両方の枝をたどります。
"

/-- Russell の逆理を二つの場合に分ける。 -/
Statement {U : Type*} (E : U → U → Prop) : ¬ ∃ R : U, ∀ x : U, E x R ↔ ¬ E x x := by
  Hint "条件を満たす対象が存在すると仮定します。"
  Hint (hidden := true) "入力例　`intro h`"
  intro h
  Hint "その対象と、すべての対象に対する所属条件を取り出します。"
  Hint (hidden := true) "入力例　`rcases {h} with ⟨R, hR⟩`"
  rcases h with ⟨R, hR⟩
  Hint (strict := true) "所属条件の変数に、今取り出した対象自身を代入します。"
  Hint (hidden := true) (strict := true) "入力例　`have hself : {E} {R} {R} ↔ ¬ {E} {R} {R} := {hR} {R}`"
  have hself : E R R ↔ ¬ E R R := hR R
  Hint (strict := true) "自己所属が成り立つかどうかで場合を分けます。"
  Hint (hidden := true) (strict := true) "入力例　`by_cases hmem : {E} {R} {R}`"
  by_cases hmem : E R R
  Hint (strict := true) "自己所属する枝では、同値の順方向からその否定を導きます。"
  Hint (hidden := true) (strict := true) "入力例　`have hn : ¬ {E} {R} {R} := {hself}.mp {hmem}`"
  have hn : ¬ E R R := hself.mp hmem
  Hint "導いた否定に自己所属の証明を渡します。"
  Hint (hidden := true) "入力例　`exact {hn} {hmem}`"
  exact hn hmem
  Hint (strict := true) "自己所属しない枝では、その否定をゴールに適用して、自己所属を示す問題に戻します。"
  Hint (hidden := true) (strict := true) "入力例　`apply {hmem}`"
  apply hmem
  Hint "同値の逆方向に、この枝で仮定した非所属を渡します。"
  Hint (hidden := true) "入力例　`exact {hself}.mpr {hmem}`"
  exact hself.mpr hmem

NewTheorem TextII.noPowerBijection
DisabledTheorem TextII.noRussellObject

Conclusion "
### 紙の証明
条件を `R` 自身に適用すると `E R R ↔ ¬ E R R` です。自己所属すると仮定すると、順方向から自己所属が否定されます。自己所属しないと仮定すると、逆方向から自己所属が従います。両方の枝で矛盾します。

ここでの `by_cases` は任意の命題に対する排中律を使います。第22回第27問の方法なら、順方向でまず非所属を証明してから逆方向を使えるので、排中律は要りません。
"
