import Game.Topics.Inference

World "Inference"
Level 7
Title "De Morganの法則：選言の否定"

Introduction "
第2ワールドの法則を復習します。今回は証明済みの `TextII.deMorganOr` を呼ぶだけでなく、両方向に一般の排中律が不要なことを自分の証明で確かめましょう。
"

/-- De Morganの法則：選言の否定。 -/
Statement (P Q : Prop) : (¬ (P ∨ Q)) ↔ (¬ P ∧ ¬ Q) := by
  Hint (strict := true) "選言を否定することと二つの否定を同時に示すことの関係を、両方向から確かめます。"
  Hint (hidden := true) (strict := true) "入力例　`constructor`"
  constructor
  Hint (strict := true) "P と Q のどちらかが成り立つことを否定する仮定を受け取ります。"
  Hint (hidden := true) (strict := true) "入力例　`intro h`"
  intro h
  Hint (strict := true) "まず P が偽、次に Q が偽であることを示します。"
  Hint (hidden := true) (strict := true) "入力例　`constructor`"
  constructor
  Hint (strict := true) "P が真だと仮定すれば、禁じられた選言を作れます。"
  Hint (hidden := true) (strict := true) "入力例　`intro hp`"
  intro hp
  Hint (strict := true) "矛盾を得るため、仮定が否定している P または Q を目標にします。"
  Hint (hidden := true) (strict := true) "入力例　`apply {h}`"
  apply h
  Hint (strict := true) "P があるので左側から選言を作ります。"
  Hint (hidden := true) (strict := true) "入力例　`left`"
  left
  Hint (strict := true) "仮定した P がそのまま左側の証明です。"
  Hint (hidden := true) (strict := true) "入力例　`exact {hp}`"
  exact hp
  Hint (strict := true) "次は Q が真だと仮定してみます。"
  Hint (hidden := true) (strict := true) "入力例　`intro hq`"
  intro hq
  Hint (strict := true) "今度も選言を作れば、元の否定に反します。"
  Hint (hidden := true) (strict := true) "入力例　`apply {h}`"
  apply h
  Hint (strict := true) "Q があるので右側から選言を作りましょう。"
  Hint (hidden := true) (strict := true) "入力例　`right`"
  right
  Hint (strict := true) "この枝の Q の証明を渡せば矛盾です。"
  Hint (hidden := true) (strict := true) "入力例　`exact {hq}`"
  exact hq
  Hint (strict := true) "逆向きでは二つの否定に加えて、P または Q が成り立つと仮定します。"
  Hint (hidden := true) (strict := true) "入力例　`intro h hpq`"
  intro h hpq
  Hint (strict := true) "選言の中で成り立つ方に応じて、使う否定を選びます。"
  Hint (hidden := true) (strict := true) "入力例　`rcases {hpq} with hp | hq`"
  rcases hpq with hp | hq
  Hint (strict := true) "P が成り立つなら、二つの否定のうち左側と矛盾します。"
  Hint (hidden := true) (strict := true) "入力例　`exact {h}.1 {hp}`"
  exact h.1 hp
  Hint (strict := true) "Q が成り立つなら、右側の否定に反します。"
  Hint (hidden := true) (strict := true) "入力例　`exact {h}.2 {hq}`"
  exact h.2 hq

Conclusion "
### 証明を振り返る
選言を否定するには二つの候補を両方とも排除する必要があります。一つでも成り立てば選言を作れるからです。この証明は与えられた選言の分解だけで進みます。
"
