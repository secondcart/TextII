import Game.Topics.Inference

World "Inference"
Level 9
Title "前件肯定：後ろ向き推論"

Introduction "
前件肯定（modus ponens）は、P と P → Q から Q を導く正しい推論です。ゴールから逆向きに、どの前提があれば結論が得られるか考えます。
"

/-- 前件肯定：後ろ向き推論。表示された命題を証明してください。 -/
Statement (P Q : Prop) (hp : P) (hpq : P → Q) : Q := by
  Hint "`apply {hpq}` で結論 Q を得るために必要な前提 P をゴールにします。"
  apply hpq
  Hint "P の証明が既にあります。`exact {hp}`。"
  exact hp

Conclusion "
数学の推論の向きは P から Q です。`apply` によるゴールの変化は逆向きの Q から P です。これは後ろ向き推論です。
"
