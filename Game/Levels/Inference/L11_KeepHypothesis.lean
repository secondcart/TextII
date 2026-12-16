import Game.Topics.Inference

World "Inference"
Level 11
Title "前件肯定：have で元の仮定も残す"

Introduction "
今回は結論 Q だけでなく、もともとの P の証明も必要です。`have` を使い、新しい仮定 hq を得た後も hp を残します。`hpq hp` は含意の証明に前件の証明を渡して得られる後件の証明です。
"

/-- 前件肯定：have で元の仮定も残す。 -/
Statement (P Q : Prop) (hp : P) (hpq : P → Q) : P ∧ Q := by
  Hint (strict := true) "最後に P も必要です。P の仮定を残して、そこから得た Q に別の名前を付けます。"
  Hint (hidden := true) (strict := true) "入力例　`have hq : {Q} := {hpq} {hp}`"
  have hq : Q := hpq hp
  Hint (strict := true) "必要な情報が二つそろったので、結論を P と Q に分けます。"
  Hint (hidden := true) (strict := true) "入力例　`constructor`"
  constructor
  Hint (strict := true) "左には残しておいた元の P を使います。"
  Hint (hidden := true) (strict := true) "入力例　`exact {hp}`"
  exact hp
  Hint (strict := true) "右には途中で名前を付けた Q を使います。"
  Hint (hidden := true) (strict := true) "入力例　`exact {hq}`"
  exact hq

Conclusion "
### 証明を振り返る
元の P と、それから導いた Q が両方必要です。Q に新しい名前を付けて P を残せば、最後に二つの証明を組にできます。
"
