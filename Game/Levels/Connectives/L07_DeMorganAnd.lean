import Game.Topics.Connectives

World "Connectives"
Level 7
Title "De Morganの法則：連言の否定"

Introduction "
「`P` と `Q` が両方とも成り立つ」という主張を否定すると、少なくとも一方は成り立たないと言えます。これは連言の否定に関する De Morgan の法則です。

順方向では第6問のように `P` の真偽で場合を分けます。逆方向では、仮定として受け取った選言を使って場合を分けます。二つの根拠の違いに注目しましょう。
"

/-- De Morganの法則：連言の否定。 -/
Statement (P Q : Prop) : ¬ (P ∧ Q) ↔ (¬ P ∨ ¬ Q) := by
  Hint "「両方は成立しない」と「少なくとも一方が成立しない」を互いに導きます。"
  Hint (hidden := true) "入力例　`constructor`"
  constructor
  Hint "まず P と Q の両立が不可能だと仮定します。"
  Hint (hidden := true) "入力例　`intro h`"
  intro h
  Hint (strict := true) "第6問の排中律を使い、P が成り立つ場合と成り立たない場合に分けましょう。"
  Hint (hidden := true) (strict := true) "入力例　`by_cases hp : {P}`"
  by_cases hp : P
  Hint "P は真と分かりました。両立を避けるには Q が偽である必要があります。"
  Hint (hidden := true) "入力例　`right`"
  right
  Hint "Q まで成り立つと仮定し、矛盾を目指します。"
  Hint (hidden := true) "入力例　`intro hq`"
  intro hq
  Hint "最初の仮定は P と Q の両立を禁じています。その両立を示せば矛盾です。"
  Hint (hidden := true) "入力例　`apply {h}`"
  apply h
  Hint "両立に必要な P と Q の証明を一つずつ用意します。"
  Hint (hidden := true) "入力例　`constructor`"
  constructor
  Hint "P は最初の場合分けで真と分かっています。"
  Hint (hidden := true) "入力例　`exact {hp}`"
  exact hp
  Hint "Q は否定を示すためにいま仮定した命題です。"
  Hint (hidden := true) "入力例　`exact {hq}`"
  exact hq
  Hint "今度は P が偽の場合なので、左側の否定を選べます。"
  Hint (hidden := true) "入力例　`left`"
  left
  Hint "P の否定は、この場合の仮定そのものです。"
  Hint (hidden := true) "入力例　`exact {hp}`"
  exact hp
  Hint "逆向きでは、一方が偽なのに両方真であると仮定します。"
  Hint (hidden := true) "入力例　`intro h hpq`"
  intro h hpq
  Hint "両方真という連言から P と Q を取り出します。"
  Hint (hidden := true) "入力例　`rcases {hpq} with ⟨hp, hq⟩`"
  rcases hpq with ⟨hp, hq⟩
  Hint "偽だと分かっているのが P と Q のどちらかで場合分けします。"
  Hint (hidden := true) "入力例　`rcases {h} with hnp | hnq`"
  rcases h with hnp | hnq
  -- 第17手と共通のヒント（変数名はゴールに合わせて表示）
  apply hnp
  -- 第18手と共通のヒント（変数名はゴールに合わせて表示）
  exact hp
  Hint "否定の仮定 {hnq} を使うには、それが否定している命題を示せば十分です。"
  Hint (hidden := true) "入力例　`apply {hnq}`"
  apply hnq
  Hint "連言から取り出した {hq} が、ちょうどその命題の証明です。"
  Hint (hidden := true) "入力例　`exact {hq}`"
  exact hq

Conclusion "
### 証明を振り返る
`P` と `Q` は両立しないとします。`P` が偽なら `¬ P` が得られます。`P` が真なら、`Q` まで真だと矛盾するので `¬ Q` が得られます。

順方向 `¬ (P ∧ Q) → ¬ P ∨ ¬ Q` では、第6問の排中律を使って `P` の真偽で場合を分けました。この向きは一般に、直観主義論理の規則だけでは証明できません。

逆方向では `¬ P ∨ ¬ Q` がすでに仮定にあります。どちらの場合も `P ∧ Q` と矛盾するので、排中律を持ち出す必要はありません。
"
