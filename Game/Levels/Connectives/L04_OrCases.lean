import Game.Topics.Connectives

World "Connectives"
Level 4
Title "選言を場合分けする"

Introduction "
連言の仮定からは二つの証明を同時に取り出せますが、選言の仮定からは取り出せません。P の場合と Q の場合に分け、各場合で Q ∨ P を示します。
"

/-- 選言を場合分けする。 -/
Statement (P Q : Prop) (h : P ∨ Q) : Q ∨ P := by
  Hint (strict := true) "P が分かる場合と Q が分かる場合では、結論のどちら側を示すかが変わります。"
  Hint (hidden := true) (strict := true) "入力例　`rcases {h} with hp | hq`"
  rcases h with hp | hq
  Hint (strict := true) "P が得られたので、順序を入れ替えた選言の右側を選びます。"
  Hint (hidden := true) (strict := true) "入力例　`right`"
  right
  Hint (strict := true) "いま選んだ側の証明は、この場合の仮定 {hp} です。"
  Hint (hidden := true) (strict := true) "入力例　`exact {hp}`"
  exact hp
  Hint (strict := true) "今度は Q が得られました。順序を入れ替えると左側です。"
  Hint (hidden := true) (strict := true) "入力例　`left`"
  left
  -- 第3手と共通のヒント（変数名はゴールに合わせて表示）
  exact hq

Conclusion "
### 証明を振り返る
`rcases h with ⟨hp, hq⟩` と `rcases h with hp | hq` の違いは、連言の分解と選言の場合分けです。後者ではどちらの場合も結論を示します。
"
