import Game.Topics.ZFCAxioms

open Set

World "ZFCAxioms"
Level 15
Title "分出で差集合を作る"

Introduction "
第14問と同じ `A` から出発して、今度は `B` にも入る元を取り除きます。否定を付けるのはどちらの所属条件でしょうか。
"

/-- 分出で差集合を作る。 -/
Statement {U : Type*} (E : U → U → Prop) (A B : U) (hSep : TextII.SeparationFor E (fun x => ¬ E x B)) : ∃ C : U, ∀ x : U, E x C ↔ E x A ∧ ¬ E x B := by
  Hint "条件の否定は `{hSep}` に入っています。第14問と同じ範囲に適用しましょう。"
  Hint (hidden := true) "入力例　`exact {hSep} {A}`"
  exact hSep A

NewTheorem TextII.diffExists
DisabledTheorem TextII.diffExists

Conclusion "
### 紙の証明
`A` の元を、`B` に属さないという条件で分出します。得た集合に `x` が入るのは、`x ∈ A` かつ `x ∉ B` のときです。`A` への所属はそのままにして、`B` への所属だけを否定しました。
"
