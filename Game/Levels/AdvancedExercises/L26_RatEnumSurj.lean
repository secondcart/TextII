import Game.Topics.AdvancedExercises

open Set

World "AdvancedExercises"
Level 26
Title "選んだ有理数の列挙は全射"

Introduction "
第25問の存在証明から一つの列を固定したら、どの有理数もそこに現れるという保証はどこにありますか。

`TextII.ratEnum` を `Classical.choose TextII.reviewRatEnumeration` と定めます。列の順番を決める公式は与えていません。
"

/-- 選んだ有理数の列挙は全射。 -/
Statement : Function.Surjective TextII.ratEnum := by
  Hint "選び出した列が満たす条件を `Classical.choose_spec` で取り出しましょう。"
  Hint (hidden := true) "入力例　`exact Classical.choose_spec TextII.reviewRatEnumeration`"
  exact Classical.choose_spec TextII.reviewRatEnumeration

NewDefinition TextII.ratEnum
NewTheorem TextII.reviewRatEnumeration

Conclusion "
### 証明を振り返る
`Classical.choose` で全射を一つ選び、`Classical.choose_spec` でその全射性を得ました。以後はどの実数を調べるときも同じ列を使います。
"
