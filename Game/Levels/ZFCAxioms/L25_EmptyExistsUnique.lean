import Game.Topics.ZFCAxioms

open Set

World "ZFCAxioms"
Level 25
Title "補充演習：空集合の一意存在"

Introduction "
空集合を含み、A を含めばその後者 A ∪ {A} も含む集合を考えます。無限公理が与える対象と、そこから分出する対象を区別します。

最初に選ぶ対象と、その選び方が条件を満たすことの証明を分けて考えます。
"

/-- 補充演習：空集合の一意存在。 -/
Statement {U : Type*} (E : U → U → Prop) (hExt : TextII.Extensional E) (hInf : TextII.InfinityAxiom E) (hSep : TextII.SeparationFor E (fun x => x ≠ x)) : ∃! e : U, TextII.EmptySpec E e := by
  Hint (strict := true) "無限と分出から存在する空集合を取り出します。"
  Hint (hidden := true) (strict := true) "入力例　`rcases TextII.emptyViaInfinitySeparation {E} {hInf} {hSep} with ⟨e, he⟩`"
  rcases TextII.emptyViaInfinitySeparation E hInf hSep with ⟨e, he⟩
  Hint (strict := true) "証人と条件を指定し、一意性を残します。"
  Hint (hidden := true) (strict := true) "入力例　`refine ⟨{e}, {he}, ?_⟩`"
  refine ⟨e, he, ?_⟩
  Hint (strict := true) "別の空集合 b を取ります。"
  Hint (hidden := true) (strict := true) "入力例　`intro b hb`"
  intro b hb
  Hint (strict := true) "外延性から得た一意性を適用します。"
  Hint (hidden := true) (strict := true) "入力例　`exact TextII.emptyUnique {E} {hExt} {b} {e} {hb} {he}`"
  exact TextII.emptyUnique E hExt b e hb he

NewTheorem TextII.emptyViaInfinitySeparation TextII.emptyUnique

Conclusion "
### 紙の証明
無限公理から集合を一つ取り、その中で x ≠ x を満たすものを分出する。該当する元はないので空集合が得られる。別の空集合があっても所属条件は同じだから、外延性によって一致する。
"
