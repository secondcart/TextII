import Game.Topics.Inference

World "Inference"
Level 11
Title "前件肯定：have で元の仮定も残す"

Introduction "
今回は結論 Q だけでなく、もともとの P の証明も必要です。`have` を使い、新しい仮定 hq を得た後も hp を残します。`hpq hp` は含意の証明に前件の証明を渡して得られる後件の証明です。
"

/-- 前件肯定：have で元の仮定も残す。表示された命題を証明してください。 -/
Statement (P Q : Prop) (hp : P) (hpq : P → Q) : P ∧ Q := by
  Hint (strict := true) "後で利用する中間結果を証明する。"
  Hint (hidden := true) "`have hq : Q := {hpq} {hp}` と書いて新しい証明を追加します。"
  have hq : Q := hpq hp
  Hint "結論を構成する条件を個別に示す。"
  Hint (hidden := true) "連言を `constructor` で分けます。"
  constructor
  Hint "得られた証明を現在の結論に適用する。"
  Hint (hidden := true) "元の P の証明が残っています。`exact {hp}`。"
  exact hp
  Hint "得られた証明を現在の結論に適用する。"
  Hint (hidden := true) "新しい Q の証明を `exact {hq}` で使います。"
  exact hq

Conclusion "
`have` で新しい事実を追加すると、元の仮定 hp を保持できます。ゲームではネストした `by` を使わず、既存の証明から hq を直接作りました。
"
