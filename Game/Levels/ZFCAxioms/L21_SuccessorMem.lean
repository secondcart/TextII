import Game.Topics.ZFCAxioms

open Set

World "ZFCAxioms"
Level 21
Title "後者は元の集合自身を含む"

Introduction "
`x` に、その `x` 自身を一つの元として付け加えた `x ∪ {x}` を「後者」と呼びます。`x` が空の場合にも、後者には必ずどんな元が入るでしょうか。
"

/-- 後者は元の集合自身を含む。 -/
Statement {U : Type*} (E : U → U → Prop) (x s : U) (hs : TextII.SuccessorSpec E x s) : E x s := by
  Hint "条件 `{hs}` のどちらの向きを使えば、後者への所属が選言に変わりますか。"
  Hint (hidden := true) "入力例　`apply ({hs} {x}).mpr`"
  apply (hs x).mpr
  Hint "もとの集合の中身を知らなくても示せる方を選びます。"
  Hint (hidden := true) "入力例　`right`"
  right
  Hint "左右に同じ対象がある等式を閉じましょう。"
  Hint (hidden := true) "入力例　`rfl`"
  rfl

NewDefinition TextII.SuccessorSpec

NewTheorem TextII.successorSelfMem
DisabledTheorem TextII.successorSelfMem

Conclusion "
### 証明を振り返る
後者への所属には、前からあった元と、今回加えた `x` 自身という二通りの理由があります。等号の方を選べば、`x ∈ x` に頼らずに `x ∈ s` が分かります。
"
