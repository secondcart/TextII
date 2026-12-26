import Game.Topics.ZFCAxioms

open Set

World "ZFCAxioms"
Level 23
Title "無限公理で最初の後者を得る"

Introduction "
第22問では使わなかった「後者を取っても `I` にとどまる」という条件を、最初の元に適用すると何が得られますか。
"

/-- 無限公理で最初の後者を得る。 -/
Statement {U : Type*} (E : U → U → Prop) (hInf : TextII.InfinityAxiom E) : ∃ I e s : U, TextII.EmptySpec E e ∧ E e I ∧ E s I ∧ TextII.SuccessorSpec E e s := by
  Hint "`{hInf}` から集合、最初の元、後者を取れる条件を取り出しましょう。"
  Hint (hidden := true) "入力例　`rcases {hInf} with ⟨I, e, he, heI, hStep⟩`"
  rcases hInf with ⟨I, e, he, heI, hStep⟩
  Hint "`{hStep}` に最初の元とその所属を渡し、後者と二つの条件を受け取ります。"
  Hint (hidden := true) "入力例　`rcases {hStep} {e} {heI} with ⟨s, hsI, hs⟩`"
  rcases hStep e heI with ⟨s, hsI, hs⟩
  Hint "`{I}` とその二つの元を、ゴールの順に証明と組み合わせましょう。"
  Hint (hidden := true) "入力例　`exact ⟨{I}, {e}, {s}, {he}, {heI}, {hsI}, {hs}⟩`"
  exact ⟨I, e, s, he, heI, hsI, hs⟩

NewTheorem TextII.infinityFirstSuccessor
DisabledTheorem TextII.infinityFirstSuccessor

Conclusion "
### 証明を振り返る
`e ∈ I` と後者についての条件から、`I` の中に `e` の後者 `s` を取れます。`e` は空なので、`s` の元になれるのは `e` 自身だけです。したがって `s` は集合で書くと `{∅}` に当たります。

### 紙で考える課題
`0 = ∅` とし、`x` の後者を `x ∪ {x}` とします。`1`、`2`、`3` を順に作り、`0` から `3` までの各集合の元をすべて挙げてください。`2` と `{2}` にはそれぞれ何個の元がありますか。
"
