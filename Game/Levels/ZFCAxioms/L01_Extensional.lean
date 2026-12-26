import Game.Topics.ZFCAxioms

open Set

World "ZFCAxioms"
Level 1
Title "同じ元を持つ対象と外延性"

Introduction "
どの対象について調べても、`A` に属することと `B` に属することが同値なら、`A = B` と言えるでしょうか。

第22回と同様に `E x A` を「`x` は `A` の元」と読みます。`TextII.Extensional E` はその問いに肯定で答えるための条件です。今回はこれを `hExt` として仮定します。
"

/-- 同じ元を持つ対象と外延性。 -/
Statement {U : Type*} (E : U → U → Prop) (hExt : TextII.Extensional E) (A B : U) (h : ∀ x : U, E x A ↔ E x B) : A = B := by
  Hint "`{hExt}` に比較する二つの対象を渡すと、残る前提はどの仮定と一致しますか。"
  Hint (hidden := true) "入力例　`exact {hExt} {A} {B} {h}`"
  exact hExt A B h

NewDefinition TextII.Extensional

NewTheorem TextII.equalOfSameMembers
DisabledTheorem TextII.equalOfSameMembers

Conclusion "
### 証明を振り返る
`h` はすべての対象について所属が一致することを述べます。その一致から等号を得る一歩に、外延性の仮定 `hExt` を使いました。
"
