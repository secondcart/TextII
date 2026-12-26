import Game.Topics.ZFCAxioms

open Set

World "ZFCAxioms"
Level 24
Title "無限公理で範囲を取り、分出で空集合を作る"

Introduction "
第22問で取り出した空集合を使わずに、第16問の分出をどこで行えるでしょうか。

今回は無限公理から分出の範囲だけを借ります。通常ルールでは、第22問の `TextII.infinityGivesEmpty` はこの問で使えません。
"

/-- 無限公理で範囲を取り、分出で空集合を作る。 -/
Statement {U : Type*} (E : U → U → Prop) (hInf : TextII.InfinityAxiom E) (hSep : TextII.SeparationFor E (fun x => x ≠ x)) : ∃ e : U, TextII.EmptySpec E e := by
  Hint "`{hInf}` から範囲だけを取り出しましょう。空集合とその証明を含む残りの部分は `-` で捨てられます。"
  Hint (hidden := true) "入力例　`rcases {hInf} with ⟨I, -⟩`"
  rcases hInf with ⟨I, -⟩
  Hint "第16問の `TextII.emptyExistsFromSeparation` に、範囲 `{I}` と分出の仮定を渡します。"
  Hint (hidden := true) "入力例　`exact TextII.emptyExistsFromSeparation {E} {I} {hSep}`"
  exact TextII.emptyExistsFromSeparation E I hSep

NewTheorem TextII.emptyViaInfinitySeparation
DisabledTheorem TextII.infinityGivesEmpty TextII.emptyViaInfinitySeparation

Conclusion "
### 証明を振り返る
`rcases hInf with ⟨I, -⟩` の `-` は、`I` 以外の情報を捨てる印です。`I` の中で `x ≠ x` を条件に分出しました。第22問と結論は同じですが、空性を保証したのは第16問で確かめた条件です。
"
