import Game.Topics.Connectives

World "Connectives"
Level 1
Title "否定の定義と矛盾"

Introduction "
`¬ P` は定義上 `P → False` です。否定を証明するには、その中身を仮定して `False` を示します。今回は P とその否定が同時に成り立たないことを証明します。`False` は命題で、`false` は Bool の値です。
"

/-- 否定の定義と矛盾。 -/
Statement (P : Prop) : ¬ (P ∧ ¬ P) := by
  Hint (strict := true) "連言の否定を、その連言から矛盾が従うという含意に読み替えます。"
  Hint (hidden := true) (strict := true) "入力例　`change ({P} ∧ ¬ {P}) → False`"
  change (P ∧ ¬ P) → False
  Hint (strict := true) "P とその否定が同時に成り立つと仮定します。"
  Hint (hidden := true) (strict := true) "入力例　`intro h`"
  intro h
  Hint (strict := true) "仮定の左側から P の証明を、右側から P を否定する証明を取り出しましょう。"
  Hint (hidden := true) (strict := true) "入力例　`rcases {h} with ⟨hp, hnp⟩`"
  rcases h with ⟨hp, hnp⟩
  Hint (strict := true) "P の否定は、P の証明を渡すと矛盾を返します。これを使って目標を P に変えます。"
  Hint (hidden := true) (strict := true) "入力例　`apply {hnp}`"
  apply hnp
  Hint (strict := true) "必要な P は、さきほど連言の左側から得たものです。"
  Hint (hidden := true) (strict := true) "入力例　`exact {hp}`"
  exact hp

NewTactic change apply

Conclusion "
### 証明を振り返る
P と ¬P がともに成り立つとすると、P の証明を ¬P に渡して矛盾を得ます。Lean で ¬P を P → False と読むのは、この使い方を表しています。
"
