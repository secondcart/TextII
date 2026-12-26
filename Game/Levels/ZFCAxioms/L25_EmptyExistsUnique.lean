import Game.Topics.ZFCAxioms

open Set

World "ZFCAxioms"
Level 25
Title "空集合の存在と一意性を合わせる"

Introduction "
第24問で作った空集合は、出発点や作り方で変わるでしょうか。第3問の外延性をどの段階で使うか考えましょう。
"

/-- 空集合の存在と一意性を合わせる。 -/
Statement {U : Type*} (E : U → U → Prop) (hExt : TextII.Extensional E) (hInf : TextII.InfinityAxiom E) (hSep : TextII.SeparationFor E (fun x => x ≠ x)) : ∃! e : U, TextII.EmptySpec E e := by
  Hint (strict := true) "第24問で得た存在の証明から、候補と空性を受け取ります。"
  Hint (hidden := true) (strict := true) "入力例　`rcases TextII.emptyViaInfinitySeparation {E} {hInf} {hSep} with ⟨e, he⟩`"
  rcases TextII.emptyViaInfinitySeparation E hInf hSep with ⟨e, he⟩
  Hint "`{e}` とその空性を渡し、一意性だけを残します。"
  Hint (hidden := true) "入力例　`refine ⟨{e}, {he}, ?_⟩`"
  refine ⟨e, he, ?_⟩
  Hint "空性を満たす別の候補と、その証明を受け取ります。"
  Hint (hidden := true) "入力例　`intro b hb`"
  intro b hb
  Hint "第3問を、別の候補から選んだ候補への等式になる順で使いましょう。"
  Hint (hidden := true) "入力例　`exact TextII.emptyUnique {E} {hExt} {b} {e} {hb} {he}`"
  exact TextII.emptyUnique E hExt b e hb he

NewTheorem TextII.emptyExistsUnique
DisabledTheorem TextII.emptyExistsUnique

Conclusion "
### 紙の証明
無限公理で範囲を取り、分出で空の対象 `e` を作ります。別の対象 `b` も空なら、どの対象についても `b` と `e` への所属は同値です。外延性により `b = e` です。これで存在と一意性の両方が分かりました。
"
