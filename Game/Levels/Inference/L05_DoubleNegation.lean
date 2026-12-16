import Game.Topics.Inference
open scoped Classical

World "Inference"
Level 5
Title "二重否定の除去と導入"

Introduction "
¬ ¬ P は (¬ P) → False です。古典論理では P と同値ですが、二方向で使う論理は異なります。順方向では背理法を、逆方向では否定の定義を使います。

この問題ではあらかじめ古典論理による場合分けを使えるようにしています。
"

/-- 二重否定の除去と導入。 -/
Statement (P : Prop) : (¬ ¬ P) ↔ P := by
  Hint (strict := true) "二重否定を外す向きと、付ける向きの違いに注意しましょう。"
  Hint (hidden := true) (strict := true) "入力例　`constructor`"
  constructor
  Hint (strict := true) "前半では「P が偽ということはない」と仮定します。"
  Hint (hidden := true) (strict := true) "入力例　`intro h`"
  intro h
  Hint (strict := true) "P を背理法で示します。もし P が偽だったらどうなりますか？"
  Hint (hidden := true) (strict := true) "入力例　`by_contra hp`"
  by_contra hp
  Hint (strict := true) "最初の仮定が否定していたものこそ、いま仮定した P の否定です。"
  Hint (hidden := true) (strict := true) "入力例　`exact {h} {hp}`"
  exact h hp
  Hint (strict := true) "後半では P とその否定を順に仮定し、矛盾を目指します。"
  Hint (hidden := true) (strict := true) "入力例　`intro hp hnp`"
  intro hp hnp
  Hint (strict := true) "P の否定に P の証明を渡すだけで矛盾です。この向きに背理法は要りません。"
  Hint (hidden := true) (strict := true) "入力例　`exact {hnp} {hp}`"
  exact hnp hp

Conclusion "
### 証明を振り返る
¬¬P のもとで ¬P を仮定すると矛盾するので、古典論理では P を得ます。逆に P からは、仮に ¬P もあれば矛盾すると直接言えます。古典論理を使ったのは前半です。
"
