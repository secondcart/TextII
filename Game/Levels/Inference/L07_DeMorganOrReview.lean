import Game.Topics.Inference

World "Inference"
Level 7
Title "De Morganの法則：選言の否定（復習）"

Introduction "
第2回第8問で示した、選言の否定についての De Morgan の法則を復習します。両方向の証明を自分で組み立て、どこで仮定から選言を作り、どこで選言を分けるかを見てみましょう。
"

/-- De Morganの法則：選言の否定（復習）。 -/
Statement (P Q : Prop) : (¬ (P ∨ Q)) ↔ (¬ P ∧ ¬ Q) := by
  Hint "選言を否定することと二つの否定を同時に示すことの関係を、両方向から確かめます。"
  Hint (hidden := true) "入力例　`constructor`"
  constructor
  Hint "P と Q のどちらかが成り立つことを否定する仮定を受け取ります。"
  Hint (hidden := true) "入力例　`intro h`"
  intro h
  Hint "まず P が偽、次に Q が偽であることを示します。"
  Hint (hidden := true) "入力例　`constructor`"
  constructor
  Hint "P が真だと仮定すれば、禁じられた選言を作れます。"
  Hint (hidden := true) "入力例　`intro hp`"
  intro hp
  Hint "矛盾を得るため、仮定が否定している P または Q を目標にします。"
  Hint (hidden := true) "入力例　`apply {h}`"
  apply h
  Hint "P があるので左側から選言を作ります。"
  Hint (hidden := true) "入力例　`left`"
  left
  Hint "仮定した P がそのまま左側の証明です。"
  Hint (hidden := true) "入力例　`exact {hp}`"
  exact hp
  Hint "次は Q が真だと仮定してみます。"
  Hint (hidden := true) "入力例　`intro hq`"
  intro hq
  Hint "今度も選言を作れば、元の否定に反します。"
  Hint (hidden := true) "入力例　`apply {h}`"
  apply h
  Hint "Q があるので右側から選言を作りましょう。"
  Hint (hidden := true) "入力例　`right`"
  right
  Hint "この枝の Q の証明を渡せば矛盾です。"
  Hint (hidden := true) "入力例　`exact {hq}`"
  exact hq
  Hint "逆向きでは二つの否定に加えて、P または Q が成り立つと仮定します。"
  Hint (hidden := true) "入力例　`intro h hpq`"
  intro h hpq
  Hint "選言の中で成り立つ方に応じて、使う否定を選びます。"
  Hint (hidden := true) "入力例　`rcases {hpq} with hp | hq`"
  rcases hpq with hp | hq
  Hint "P が成り立つなら、二つの否定のうち左側と矛盾します。"
  Hint (hidden := true) "入力例　`exact {h}.1 {hp}`"
  exact h.1 hp
  Hint "Q が成り立つなら、右側の否定に反します。"
  Hint (hidden := true) "入力例　`exact {h}.2 {hq}`"
  exact h.2 hq

Conclusion "
### 証明を振り返る
`P ∨ Q` が成り立たないとします。`P` だけでも、`Q` だけでも選言を作れるので、`P` と `Q` はどちらも成り立ちません。

逆に `¬ P` と `¬ Q` が分かれば、`P ∨ Q` のどちらの側からも矛盾します。両方向とも、選言を作る操作と分ける操作で証明でき、排中律は要りません。
"
