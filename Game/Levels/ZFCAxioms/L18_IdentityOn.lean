import Game.Topics.ZFCAxioms

open Set

World "ZFCAxioms"
Level 18
Title "集合の各元に恒等対応を適用する"

Introduction "
第17問の結果を `A` の各元に適用するとき、入力が `A` に属する証明はどこで必要になるでしょうか。
"

/-- 集合の各元に恒等対応を適用する。 -/
Statement {U : Type*} (E : U → U → Prop) (A : U) : ∀ x : U, E x A → ∃! y : U, y = x := by
  Hint "任意の対象と、それが範囲 `{A}` に入る証明を受け取ります。"
  Hint (hidden := true) "入力例　`intro x hx`"
  intro x hx
  Hint "第17問の一意存在に、いま取った入力だけを渡しましょう。"
  Hint (hidden := true) "入力例　`exact TextII.identityUnique {x}`"
  exact TextII.identityUnique x

NewTheorem TextII.identityUniqueOn
DisabledTheorem TextII.identityUniqueOn

Conclusion "
### 証明を振り返る
第17問の一意存在はすべての入力で成り立つので、`hx : E x A` を使わずに証明できます。`A` の元に限って述べ直すと、置換に渡す前提の形になります。
"
