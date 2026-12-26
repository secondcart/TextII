import Game.Topics.ZFCAxioms

open Set

World "ZFCAxioms"
Level 14
Title "分出で共通部分を作る"

Introduction "
`A` の元だけを調べるとき、もう一つどんな条件を確認すれば `A ∩ B` を作れるでしょうか。
"

/-- 分出で共通部分を作る。 -/
Statement {U : Type*} (E : U → U → Prop) (A B : U) (hSep : TextII.SeparationFor E (fun x => E x B)) : ∃ C : U, ∀ x : U, E x C ↔ E x A ∧ E x B := by
  Hint "`{hSep}` に含まれているのは `{B}` への所属条件です。残る引数には何を渡しますか。"
  Hint (hidden := true) "入力例　`exact {hSep} {A}`"
  exact hSep A

NewTheorem TextII.interExists
DisabledTheorem TextII.interExists

Conclusion "
### 紙の証明
`A` を範囲とし、`B` に属するという条件で分出します。得た集合 `C` に `x` が入るのは、`x ∈ A` と `x ∈ B` がともに成り立つときです。これは共通部分の所属条件です。
"
