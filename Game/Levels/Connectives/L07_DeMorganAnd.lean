import Game.Topics.Connectives

World "Connectives"
Level 7
Title "De Morganの法則：連言の否定"

Introduction "
「両方が成り立つわけではない」は「少なくとも一方が成り立たない」と同値です。順方向では P の真偽で場合分けし、逆方向では与えられた選言を場合分けします。複数ゴールは Typewriter で先頭から順に解きます。
"

/-- De Morganの法則：連言の否定。 -/
Statement (P Q : Prop) : ¬ (P ∧ Q) ↔ (¬ P ∨ ¬ Q) := by
  Hint (strict := true) "「両方は成立しない」と「少なくとも一方が成立しない」を互いに導きます。"
  Hint (hidden := true) (strict := true) "入力例　`constructor`"
  constructor
  Hint (strict := true) "まず P と Q の両立が不可能だと仮定します。"
  Hint (hidden := true) (strict := true) "入力例　`intro h`"
  intro h
  Hint (strict := true) "どちらの否定を示せばよいか決めるため、P の真偽を調べます。"
  Hint (hidden := true) (strict := true) "入力例　`by_cases hp : {P}`"
  by_cases hp : P
  Hint (strict := true) "P は真と分かりました。両立を避けるには Q が偽である必要があります。"
  Hint (hidden := true) (strict := true) "入力例　`right`"
  right
  Hint (strict := true) "Q まで成り立つと仮定し、矛盾を目指します。"
  Hint (hidden := true) (strict := true) "入力例　`intro hq`"
  intro hq
  Hint (strict := true) "最初の仮定は P と Q の両立を禁じています。その両立を示せば矛盾です。"
  Hint (hidden := true) (strict := true) "入力例　`apply {h}`"
  apply h
  Hint (strict := true) "両立に必要な P と Q の証明を一つずつ用意します。"
  Hint (hidden := true) (strict := true) "入力例　`constructor`"
  constructor
  Hint (strict := true) "P は最初の場合分けで真と分かっています。"
  Hint (hidden := true) (strict := true) "入力例　`exact {hp}`"
  exact hp
  Hint (strict := true) "Q は否定を示すためにいま仮定した命題です。"
  Hint (hidden := true) (strict := true) "入力例　`exact {hq}`"
  exact hq
  Hint (strict := true) "今度は P が偽の場合なので、左側の否定を選べます。"
  Hint (hidden := true) (strict := true) "入力例　`left`"
  left
  Hint (strict := true) "P の否定は、この場合の仮定そのものです。"
  Hint (hidden := true) (strict := true) "入力例　`exact {hp}`"
  exact hp
  Hint (strict := true) "逆向きでは、一方が偽なのに両方真であると仮定します。"
  Hint (hidden := true) (strict := true) "入力例　`intro h hpq`"
  intro h hpq
  Hint (strict := true) "両方真という連言から P と Q を取り出します。"
  Hint (hidden := true) (strict := true) "入力例　`rcases {hpq} with ⟨hp, hq⟩`"
  rcases hpq with ⟨hp, hq⟩
  Hint (strict := true) "偽だと分かっているのが P と Q のどちらかで場合分けします。"
  Hint (hidden := true) (strict := true) "入力例　`rcases {h} with hnp | hnq`"
  rcases h with hnp | hnq
  -- 第17手と共通のヒント（変数名はゴールに合わせて表示）
  apply hnp
  -- 第18手と共通のヒント（変数名はゴールに合わせて表示）
  exact hp
  Hint (strict := true) "否定の仮定 {hnq} を使うには、それが否定している命題を示せば十分です。"
  Hint (hidden := true) (strict := true) "入力例　`apply {hnq}`"
  apply hnq
  Hint (strict := true) "連言から取り出した {hq} が、ちょうどその命題の証明です。"
  Hint (hidden := true) (strict := true) "入力例　`exact {hq}`"
  exact hq

Conclusion "
### 証明を振り返る
P と Q が両立しないとします。P が偽なら ¬P、P が真なら Q は偽なので ¬Q です。逆に少なくとも一方が偽なら、両方真とはなり得ません。順方向で P の真偽による場合分けを使いました。
"
