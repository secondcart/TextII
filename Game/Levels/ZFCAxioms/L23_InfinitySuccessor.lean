import Game.Topics.ZFCAxioms

open Set

World "ZFCAxioms"
Level 23
Title "無限公理：後者について閉じていること"

Introduction "
空集合を含み、A を含めばその後者 A ∪ {A} も含む集合を考えます。無限公理が与える対象と、そこから分出する対象を区別します。

空集合 e に後者の存在条件を適用します。
"

/-- 無限公理：後者について閉じていること。 -/
Statement {U : Type*} (E : U → U → Prop) (hInf : TextII.InfinityAxiom E) : ∃ I e s : U, TextII.EmptySpec E e ∧ E e I ∧ E s I ∧ TextII.SuccessorSpec E e s := by
  Hint (strict := true) "帰納的な対象とその条件を取り出します。"
  Hint (hidden := true) (strict := true) "入力例　`rcases {hInf} with ⟨I, e, he, heI, hStep⟩`"
  rcases hInf with ⟨I, e, he, heI, hStep⟩
  Hint (strict := true) "空集合 {e} に後者の存在条件を適用します。"
  Hint (hidden := true) (strict := true) "入力例　`rcases {hStep} {e} {heI} with ⟨s, hsI, hs⟩`"
  rcases hStep e heI with ⟨s, hsI, hs⟩
  Hint (strict := true) "最初の二つの段階と所属条件をまとめます。"
  Hint (hidden := true) (strict := true) "入力例　`exact ⟨{I}, {e}, {s}, {he}, {heI}, {hsI}, {hs}⟩`"
  exact ⟨I, e, s, he, heI, hsI, hs⟩

NewTheorem TextII.infinityGivesEmpty

Conclusion "
### 証明を振り返る
帰納的な集合には空集合があり、各元の後者も入ります。空集合にこの閉性を一度適用すれば、最初の後者まで取り出せます。
"
