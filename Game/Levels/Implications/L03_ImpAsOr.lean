import Game.Topics.Implications

World "Implications"
Level 3
Title "含意を選言で表す"

Introduction "
命題 P → Q が偽なのは P が真かつ Q が偽のときだけです。¬ P ∨ Q が偽となるのも同じ場合です。今回は真理値表ではなく、順方向は P の真偽、逆方向は選言の分解で証明します。
"

/-- 含意を選言で表す。 -/
Statement (P Q : Prop) : (P → Q) ↔ (¬ P ∨ Q) := by
  Hint "含意が真になる条件を、「前提が偽」か「結論が真」という選言と両方向で比べます。"
  Hint (hidden := true) "入力例　`constructor`"
  constructor
  Hint "まず P ならば Q が成り立つと仮定します。"
  Hint (hidden := true) "入力例　`intro h`"
  intro h
  Hint (strict := true) "P の真偽によって、選言のどちら側が使えるかが決まります。"
  Hint (hidden := true) (strict := true) "入力例　`by_cases hp : {P}`"
  by_cases hp : P
  Hint "P が真なら、含意から Q が出るはずです。選言の右側へ進みます。"
  Hint (hidden := true) "入力例　`right`"
  right
  Hint "P から Q を導く含意を使い、必要な前提を確認します。"
  Hint (hidden := true) "入力例　`apply {h}`"
  apply h
  Hint "その前提 P は場合分けで得ています。"
  Hint (hidden := true) "入力例　`exact {hp}`"
  exact hp
  Hint "P が偽の場合は、左側の否定を選びます。"
  Hint (hidden := true) "入力例　`left`"
  left
  Hint "場合分けで得たのがまさに P の否定です。"
  Hint (hidden := true) "入力例　`exact {hp}`"
  exact hp
  Hint "逆向きでは選言と P を仮定して、Q を示します。"
  Hint (hidden := true) "入力例　`intro h hp`"
  intro h hp
  Hint "選言のうち、P の否定が得られる場合と Q 自身が得られる場合を分けます。"
  Hint (hidden := true) "入力例　`rcases {h} with hnp | hq`"
  rcases h with hnp | hq
  Hint (strict := true) "最初の枝では P とその否定がそろっています。矛盾を示せば十分です。"
  Hint (hidden := true) (strict := true) "入力例　`exfalso`"
  exfalso
  Hint "P の否定を使うと、残るのは P の証明です。"
  Hint (hidden := true) "入力例　`apply {hnp}`"
  apply hnp
  Hint "含意の前提として受け取った P を使えます。"
  Hint (hidden := true) "入力例　`exact {hp}`"
  exact hp
  Hint "もう一つの枝では、選言の右から得た Q が直接使えます。"
  Hint (hidden := true) "入力例　`exact {hq}`"
  exact hq

Conclusion "
### 証明を振り返る
P が偽なら ¬P が成り立ち、真なら含意によって Q が従います。逆に ¬P または Q のもとで P を仮定すると、前者は矛盾し、後者からはすぐに Q を得ます。
"
