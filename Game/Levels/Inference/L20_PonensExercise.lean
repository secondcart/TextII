import Game.Topics.Inference

World "Inference"
Level 20
Title "演習5.2(2)：前件肯定を一行で表す"

Introduction "
真理値表では P と P → Q がともに真となる行は P と Q が真の場合だけです。第9・10問と同じ命題を、今回は証明項を直接渡して証明しましょう。
"

/-- 演習5.2(2)：前件肯定を一行で表す。表示された命題を証明してください。 -/
Statement (P Q : Prop) (hp : P) (hpq : P → Q) : Q := by
  Hint "と書くと、含意に P の証明を渡し Q を得られます。"
  Hint (hidden := true) "`exact {hpq} {hp}` と書くと、含意に P の証明を渡し Q を得られます。"
  exact hpq hp

Conclusion "
`hpq hp` は Q の証明を表します。`apply hpq; exact hp`、`apply hpq at hp; exact hp`、`exact hpq hp` はこの例では同じ前件肯定を実行します。前二者はゴールや仮定を変化させ、最後は完成した証明を直接渡します。
"
