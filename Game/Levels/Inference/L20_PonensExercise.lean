import Game.Topics.Inference

World "Inference"
Level 20
Title "前件肯定を一行で表す"

Introduction "
真理値表では P と P → Q がともに真となる行は P と Q が真の場合だけです。第9・10問と同じ命題を、今回は証明項を直接渡して証明しましょう。
"

/-- 前件肯定を一行で表す。 -/
Statement (P Q : Prop) (hp : P) (hpq : P → Q) : Q := by
  Hint (strict := true) "P から Q を得る規則と、その入力となる P がそろっています。一度の適用で Q を作れます。"
  Hint (hidden := true) (strict := true) "入力例　`exact {hpq} {hp}`"
  exact hpq hp

Conclusion "
### 紙の証明
P が真であり、さらに P ならば Q であることが分かっています。含意の前提は満たされているので Q を得ます。この推論が前件肯定です。
"
