import Game.Topics.Inference

World "Inference"
Level 21
Title "演習5.2(3)：前件否定の反例"

Introduction "
P → Q と ¬P から ¬Q を導く前件否定は一般には誤りです。真理値表で P=偽、Q=真 の行を考えます。前提は両方真ですが結論 ¬Q は偽です。Lean では `¬ False` は `False → False` と定義上同じです。
"

/-- 演習5.2(3)：前件否定の反例。表示された命題を証明してください。 -/
Statement : ¬ (∀ P Q : Prop, (P → Q) → ¬ P → ¬ Q) := by
  Hint "前件否定が任意の命題に成り立つと仮定します。。"
  Hint (hidden := true) "前件否定が任意の命題に成り立つと仮定します。`intro h`。"
  intro h
  Hint (strict := true) "False → True の証明を  で作ります。"
  Hint (hidden := true) "False → True の証明を `have hpq : False → True := fun _ => True.intro` で作ります。"
  have hpq : False → True := fun _ => True.intro
  Hint (strict := true) "¬ False は False → False です。 で証明します。"
  Hint (hidden := true) "¬ False は False → False です。`have hnp : ¬ False := fun hf => hf` で証明します。"
  have hnp : ¬ False := fun hf => hf
  Hint "P=False、Q=True を代入すると ¬ True が得られます。 で矛盾を得ます。"
  Hint (hidden := true) "P=False、Q=True を代入すると ¬ True が得られます。`exact {h} False True {hpq} {hnp} True.intro` で矛盾を得ます。"
  exact h False True hpq hnp True.intro

Conclusion "
後件肯定と前件否定は一般の推論規則としては妥当ではありません。特定の命題の逆や裏が成り立つことまで否定しているわけではありません。これで論理の章の学習は終了です。次は集合と要素へ進みます。
"
