import Game.Topics.Inference

World "Inference"
Level 9
Title "前件肯定：後ろ向き推論"

Introduction "
前件肯定（modus ponens）は、P と P → Q から Q を導く正しい推論です。ゴールから逆向きに、どの前提があれば結論が得られるか考えます。
"

/-- 前件肯定：後ろ向き推論。 -/
Statement (P Q : Prop) (hp : P) (hpq : P → Q) : Q := by
  Hint (strict := true) "結論 Q を出力とする含意を探し、その前提を次の目標にしましょう。"
  Hint (hidden := true) (strict := true) "入力例　`apply {hpq}`"
  apply hpq
  Hint (strict := true) "残った P は最初の仮定として与えられています。"
  Hint (hidden := true) (strict := true) "入力例　`exact {hp}`"
  exact hp

Conclusion "
### 証明を振り返る
Q を求めて P → Q の方を先に見ると、何があれば十分かが分かります。このように結論から必要な前提へさかのぼるのが後ろ向きの推論です。
"
