import Game.Topics.ZFCAxioms

open Set

World "ZFCAxioms"
Level 16
Title "分出から空集合の存在"

Introduction "
分出では、出発点 A の元のうち条件を満たすものだけを残せます。どの集合を出発点にし、残したい元をどう選ぶか考えましょう。

x が自分と異なるという条件で分出します。
"

/-- 分出から空集合の存在。 -/
Statement {U : Type*} (E : U → U → Prop) (A : U) (hSep : TextII.SeparationFor E (fun x => x ≠ x)) : ∃ e : U, TextII.EmptySpec E e := by
  Hint (strict := true) "x が自分と異なるという条件で分出します。"
  Hint (hidden := true) (strict := true) "入力例　`rcases {hSep} {A} with ⟨e, he⟩`"
  rcases hSep A with ⟨e, he⟩
  Hint (strict := true) "{e} を空集合の候補にします。"
  Hint (hidden := true) (strict := true) "入力例　`refine ⟨{e}, ?_⟩`"
  refine ⟨e, ?_⟩
  Hint (strict := true) "任意の x が {e} に属すると仮定します。"
  Hint (hidden := true) (strict := true) "入力例　`intro x hx`"
  intro x hx
  Hint (strict := true) "所属条件の第二成分を取り出します。途中で使う `{x} ≠ {x}` を先に示しましょう。"
  Hint (hidden := true) (strict := true) "入力例　`have hn : {x} ≠ {x} := (({he} {x}).mp {hx}).2`"
  have hn : x ≠ x := ((he x).mp hx).2
  Hint (strict := true) "反射律と矛盾するので {e} に元はありません。"
  Hint (hidden := true) (strict := true) "入力例　`exact {hn} rfl`"
  exact hn rfl

NewTheorem TextII.diffExists

Conclusion "
### 証明を振り返る
出発点の集合から x ≠ x を満たす元だけを分出します。どの元も自分自身に等しいので、できた集合には元がありません。
"
