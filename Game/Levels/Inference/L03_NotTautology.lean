import Game.Topics.Inference

World "Inference"
Level 3
Title "含意は一般には恒真式ではない"

Introduction "
「どんな命題 `P` と `Q` を選んでも `P → Q` が成り立つ」という主張に、反例を一つ挙げましょう。第2問の表のどの行が使えるでしょうか。

ここからは命題を扱います。Lean では真の命題を `True`、偽の命題を `False` と書き、`True.intro` は `True` の証明です。
"

/-- 含意は一般には恒真式ではない。 -/
Statement : ¬ (∀ P Q : Prop, P → Q) := by
  Hint "否定を示すため、まず全称命題が成り立つと仮定します。"
  Hint (hidden := true) "入力例　`intro h`"
  intro h
  Hint "含意が成り立たない行はどれでしょうか。その行の前件と後件を、この順に全称仮定に渡しましょう。"
  Hint (hidden := true) "入力例　`apply {h} True False`"
  apply h True False
  Hint "選んだ前件を証明すれば矛盾が得られます。導入で紹介した証明を使いましょう。"
  Hint (hidden := true) "入力例　`exact True.intro`"
  exact True.intro

NewTheorem True.intro

Conclusion "
### 証明を振り返る
`P` に `True`、`Q` に `False` を入れると、仮定から `True → False` が得られます。これに `True.intro` を渡すと矛盾します。全称命題を否定するには、含意が破れる一行を見つければ十分です。
"
