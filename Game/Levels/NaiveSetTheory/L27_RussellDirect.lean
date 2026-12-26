import Game.Topics.NaiveSetTheory

open Set

World "NaiveSetTheory"
Level 27
Title "Russell の逆理を同値の二方向から示す"

Introduction "
第11問の結論を、今度は第10〜12問の定理を使わずに導けますか。ここでは範囲を限らない `hR` に戻ります。

第21回第4問の `TextII.cantorNegOfIff` は、同値の順方向から否定を取り出す補題です。そこから先を自分で組み立てましょう。通常ルールでは、第10〜12問の定理、第21回第5問の `TextII.cantorNotIffNot` と、この問の結論を直接使うことはできません。
"

/-- Russell の逆理を同値の二方向から示す。 -/
Statement {U : Type*} (E : U → U → Prop) (R : U) (hR : TextII.RussellSpec E R) : False := by
  Hint (strict := true) "`{hR}` はどの対象にも使えます。自己所属とその否定が左右に並ぶように代入しましょう。"
  Hint (hidden := true) (strict := true) "入力例　`have hi : {E} {R} {R} ↔ ¬ {E} {R} {R} := {hR} {R}`"
  have hi : E R R ↔ ¬ E R R := hR R
  Hint (strict := true) "`{hi}` の順方向に自己所属の証明を渡すと、その証明を否定できます。第21回第4問で、この議論をどんな否定にまとめましたか。"
  Hint (hidden := true) (strict := true) "入力例　`have hn : ¬ {E} {R} {R} := TextII.cantorNegOfIff ({E} {R} {R}) {hi}`"
  have hn : ¬ E R R := TextII.cantorNegOfIff (E R R) hi
  Hint (strict := true) "まだ使っていない `{hi}` の逆方向に `{hn}` を渡すと、何が戻りますか。"
  Hint (hidden := true) (strict := true) "入力例　`have hp : {E} {R} {R} := {hi}.mpr {hn}`"
  have hp : E R R := hi.mpr hn
  Hint "先に得た否定 `{hn}` に、いま取り戻した自己所属の証明 `{hp}` を渡しましょう。"
  Hint (hidden := true) "入力例　`exact {hn} {hp}`"
  exact hn hp

NewTheorem TextII.russellDirect
DisabledTheorem TextII.russellContradiction TextII.russellSelf TextII.noRussellObject TextII.cantorNotIffNot TextII.russellDirect

Conclusion "
### 紙の証明
`R` 自身を代入すると `R ∈ R ↔ R ∉ R` です。もし `R ∈ R` なら、順方向から `R ∉ R` も得られて矛盾します。これで `R ∉ R` が証明できました。逆方向にこの否定を渡すと `R ∈ R` が得られ、再び矛盾します。

最初の矛盾で否定を証明し、その否定を二度目の矛盾に使いました。排中律で二つの場合に分ける必要はありません。
"
