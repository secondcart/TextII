import Game.Topics.Inference

World "Inference"
Level 10
Title "前件肯定：前向き推論"

Introduction "
第9問と同じ命題を、あえて別の方法で解きます。`apply hpq at hp` は仮定 hp に含意 hpq を適用します。この単純な例では hp : P が hp : Q に置き換わり、ゴール Q は変わりません。
"

/-- 前件肯定：前向き推論。表示された命題を証明してください。 -/
Statement (P Q : Prop) (hp : P) (hpq : P → Q) : Q := by
  Hint "仮定 hp を Q の証明に変えます。。"
  Hint (hidden := true) "仮定 hp を Q の証明に変えます。`apply {hpq} at {hp}`。"
  apply hpq at hp
  Hint "得られた証明を現在の結論に適用する。"
  Hint (hidden := true) "今の hp は Q の証明です。`exact {hp}`。"
  exact hp

Conclusion "
`apply ... at` は仮定から結論へ進む前向き推論です。前の問題とゴール・仮定の変化を比較してください。元の P の証明を後でも使う場合は次の問題の `have` が適切です。
"
