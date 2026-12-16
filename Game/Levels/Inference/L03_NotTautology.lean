import Game.Topics.Inference

World "Inference"
Level 3
Title "含意は一般には恒真式ではない"

Introduction "
すべての P、Q について P → Q が成立するわけではありません。反例となる真理値の組合せを選び、全称命題を否定します。`True.intro` は命題 True の証明です。
"

/-- 含意は一般には恒真式ではない。表示された命題を証明してください。 -/
Statement : ¬ (∀ P Q : Prop, P → Q) := by
  Hint "すべての命題に対して含意が成り立つと仮定します。。"
  Hint (hidden := true) "すべての命題に対して含意が成り立つと仮定します。`intro h`。"
  intro h
  Hint "P を True、Q を False として具体化します。。"
  Hint (hidden := true) "P を True、Q を False として具体化します。`apply {h} True False`。"
  apply h True False
  Hint "得られた証明を現在の結論に適用する。"
  Hint (hidden := true) "ゴール True は `exact True.intro` で示せます。"
  exact True.intro

NewTheorem True.intro

Conclusion "
P = True、Q = False を選ぶと、仮定から True → False が得られてしまいます。True の証明を渡して矛盾しました。特定の含意が真であることと、論理式が恒真式であることは異なります。
"
