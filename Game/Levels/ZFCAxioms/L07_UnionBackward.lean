import Game.Topics.ZFCAxioms

open Set

World "ZFCAxioms"
Level 7
Title "二つの所属先から和集合へ戻る"

Introduction "
第6問の矢印を逆にたどります。`x` が `A` か `B` に属するとき、`C` の中に `x` を含む集合があるとどう説明できますか。
"

/-- 二つの所属先から和集合へ戻る。 -/
Statement {U : Type*} (E : U → U → Prop) (A B C S x : U) (hC : ∀ z : U, E z C ↔ z = A ∨ z = B) (hS : ∀ z : U, E z S ↔ ∃ D : U, E D C ∧ E z D) (hx : E x A ∨ E x B) : E x S := by
  Hint "`{hS}` の逆方向で、所属先を一つ見つける問題に変えましょう。"
  Hint (hidden := true) "入力例　`apply ({hS} {x}).mpr`"
  apply (hS x).mpr
  Hint "`{hx}` にある二つの可能性を分けます。"
  Hint (hidden := true) "入力例　`rcases {hx} with hxA | hxB`"
  rcases hx with hxA | hxB
  Hint "`{hxA}` をそのまま使える所属先はどれでしょうか。"
  Hint (hidden := true) "入力例　`refine ⟨{A}, ?_, {hxA}⟩`"
  refine ⟨A, ?_, hxA⟩
  Hint "`{hC}` の選言の左に反射律を使います。"
  Hint (hidden := true) "入力例　`exact ({hC} {A}).mpr (Or.inl rfl)`"
  exact (hC A).mpr (Or.inl rfl)
  Hint "今度は `{hxB}` がどの集合への所属を表すか見てください。"
  Hint (hidden := true) "入力例　`refine ⟨{B}, ?_, {hxB}⟩`"
  refine ⟨B, ?_, hxB⟩
  Hint "`{hC}` のもう一つの候補に反射律を使います。"
  Hint (hidden := true) "入力例　`exact ({hC} {B}).mpr (Or.inr rfl)`"
  exact (hC B).mpr (Or.inr rfl)

NewTheorem TextII.binaryUnionBackward
DisabledTheorem TextII.binaryUnionBackward

Conclusion "
### 証明を振り返る
`x ∈ A` の場合は `A` が、`x ∈ B` の場合は `B` が、求める `C` の元です。どちらも和集合の所属条件を満たすので `x ∈ S` です。
"
