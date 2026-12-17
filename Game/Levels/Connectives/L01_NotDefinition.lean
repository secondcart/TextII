import Game.Topics.Connectives

World "Connectives"
Level 1
Title "否定の定義と矛盾"

Introduction "
`¬ P` は定義上 `P → False` です。否定を証明するには、その中身を仮定して `False` を示します。今回は P とその否定が同時に成り立たないことを証明します。`False` は命題で、`false` は `Bool` の値です。
"

/-- 否定の定義と矛盾。 -/
Statement (P : Prop) : ¬ (P ∧ ¬ P) := by
  Hint "連言の否定を、その連言から矛盾が従うという含意に読み替えます。"
  Hint (hidden := true) "入力例　`change ({P} ∧ ¬ {P}) → False`"
  change (P ∧ ¬ P) → False
  Hint "P とその否定が同時に成り立つと仮定します。"
  Hint (hidden := true) "入力例　`intro h`"
  intro h
  Hint "仮定の左側から P の証明を、右側から P を否定する証明を取り出しましょう。"
  Hint (hidden := true) "入力例　`rcases {h} with ⟨hp, hnp⟩`"
  rcases h with ⟨hp, hnp⟩
  Hint "P の否定は、P の証明を渡すと矛盾を返します。これを使って目標を P に変えます。"
  Hint (hidden := true) "入力例　`apply {hnp}`"
  apply hnp
  Hint "必要な P は、さきほど連言の左側から得たものです。"
  Hint (hidden := true) "入力例　`exact {hp}`"
  exact hp

NewTactic change apply

Conclusion "
### 証明を振り返る
`P` と `¬ P` がともに成り立つと仮定しました。`¬ P` は `P → False` なので、`hnp : ¬ P` に `hp : P` を渡すと `hnp hp : False` が得られ、矛盾します。

最初の `change` は、`¬ (P ∧ ¬ P)` を `(P ∧ ¬ P) → False` と書いて、否定の意味を目に見える形にしたものです。二つは定義上同じなので、`change` を省き、最初から `intro h` と入力しても証明を進められます。
"
