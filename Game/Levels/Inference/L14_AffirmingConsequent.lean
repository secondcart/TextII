import Game.Topics.Inference

World "Inference"
Level 14
Title "誤った推論：後件肯定の反例"

Introduction "
`P → Q` と `Q` から `P` へ戻る推論を**後件肯定**といいます。この推論がいつでも正しいと仮定して、反例を一つ探しましょう。第3問で全称仮定に二つの命題を渡した方法が使えます。
"

/-- 誤った推論：後件肯定の反例。 -/
Statement : ¬ (∀ P Q : Prop, (P → Q) → Q → P) := by
  Hint "どんな二つの命題についても後件肯定が使えると仮定します。"
  Hint (hidden := true) "入力例　`intro h`"
  intro h
  Hint "二つの前提がともに真で、推論の結論だけが偽になる行はどれでしょうか。その行の命題を全称仮定に渡しましょう。"
  Hint (hidden := true) "入力例　`apply {h} False True`"
  apply h False True
  Hint "最初のゴールは推論に必要な含意です。まずその前件を仮定しましょう。"
  Hint (hidden := true) "入力例　`intro hf`"
  intro hf
  Hint "今のゴールは前件に頼らずに示せます。第3問で使った証明を思い出しましょう。"
  Hint (hidden := true) "入力例　`exact True.intro`"
  exact True.intro
  Hint (strict := true) "残ったのはもう一つの前提、後件そのものです。直前と同じ証明を使えます。"
  Hint (hidden := true) (strict := true) "入力例　`exact True.intro`"
  exact True.intro

Conclusion "
### 紙の証明
`P` が偽、`Q` が真のとき、`P → Q` と `Q` は両方とも真ですが、結論の `P` は偽です。したがって後件肯定は一般には使えません。

例えば、整数について `P` を「4 の倍数である」、`Q` を「偶数である」とします。4 の倍数は必ず偶数です。ところが 6 は偶数でも 4 の倍数ではありません。`Q` が成り立つだけでは、十分条件の一つである `P` まで成り立つとはいえません。

### 紙で考える課題
`P`、`Q`、`P → Q`、`(P → Q) ∧ Q`、`((P → Q) ∧ Q) → P` の5列で、4行の真理値表を作ってください。どの行が後件肯定の反例ですか。前提の一方が偽の行を反例にできない理由も説明してください。
"
