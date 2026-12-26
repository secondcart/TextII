import Game.Topics.ZFCAxioms

open Set

World "ZFCAxioms"
Level 22
Title "無限公理から空集合を取り出す"

Introduction "
第21問の操作を繰り返せる集合に、出発点も入っているとしたら、何が直ちに取り出せるでしょうか。

今回の `TextII.InfinityAxiom E` は、空集合を元に持ち、後者を取る操作で閉じた `I` の存在を仮定します。最小のそのような集合を指定する条件は含めていません。
"

/-- 無限公理から空集合を取り出す。 -/
Statement {U : Type*} (E : U → U → Prop) (hInf : TextII.InfinityAxiom E) : ∃ e : U, TextII.EmptySpec E e := by
  Hint "`{hInf}` を、二つの対象とそれらに関する三つの条件に分けます。"
  Hint (hidden := true) "入力例　`rcases {hInf} with ⟨I, e, he, heI, hStep⟩`"
  rcases hInf with ⟨I, e, he, heI, hStep⟩
  Hint "今回必要な対象はどちらですか。元がないことの証明を添えましょう。"
  Hint (hidden := true) "入力例　`exact ⟨{e}, {he}⟩`"
  exact ⟨e, he⟩

NewDefinition TextII.InfinityAxiom

NewTheorem TextII.infinityGivesEmpty
DisabledTheorem TextII.infinityGivesEmpty

Conclusion "
### 証明を振り返る
この形の無限公理では、`I` と空集合 `e` が一緒に与えられます。`e` と空性の証明を組にすれば、後者についての条件を使う前に目的が達成できます。
"
