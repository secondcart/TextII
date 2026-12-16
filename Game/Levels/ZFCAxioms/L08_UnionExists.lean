import Game.Topics.ZFCAxioms

open Set

World "ZFCAxioms"
Level 8
Title "対と和集合の公理から二集合の和の存在"

Introduction "
和集合公理は集合族に適用します。二集合の和を作るには、対の公理でまず集合族を作る必要があります。
"

/-- 対と和集合の公理から二集合の和の存在。 -/
Statement {U : Type*} (E : U → U → Prop) (hPair : TextII.PairAxiom E) (hUnion : TextII.UnionAxiom E) (A B : U) : ∃ S : U, ∀ x : U, E x S ↔ E x A ∨ E x B := by
  Hint (strict := true) "まず {A} と {B} からなる集合族 C を作ります。"
  Hint (hidden := true) (strict := true) "入力例　`rcases {hPair} {A} {B} with ⟨C, hC⟩`"
  rcases hPair A B with ⟨C, hC⟩
  Hint (strict := true) "次に和集合公理を {C} に適用します。"
  Hint (hidden := true) (strict := true) "入力例　`rcases {hUnion} {C} with ⟨S, hS⟩`"
  rcases hUnion C with ⟨S, hS⟩
  Hint (strict := true) "{S} を和集合の証人とします。"
  Hint (hidden := true) (strict := true) "入力例　`refine ⟨{S}, ?_⟩`"
  refine ⟨S, ?_⟩
  Hint (strict := true) "任意の対象 x の所属条件を証明します。"
  Hint (hidden := true) (strict := true) "入力例　`intro x`"
  intro x
  Hint (strict := true) "同値を二方向に分けます。最初は `{E} {x} {S} → {E} {x} {A} ∨ {E} {x} {B}` です。"
  Hint (hidden := true) (strict := true) "入力例　`constructor`"
  constructor
  Hint (strict := true) "{S} への所属を仮定します。"
  Hint (hidden := true) (strict := true) "入力例　`intro hx`"
  intro hx
  Hint (strict := true) "目標は `{E} {x} {A} ∨ {E} {x} {B}` です。第6問の順方向を使います。"
  Hint (hidden := true) (strict := true) "入力例　`exact TextII.binaryUnionForward {E} {A} {B} {C} {S} {x} {hC} {hS} {hx}`"
  exact TextII.binaryUnionForward E A B C S x hC hS hx
  Hint (strict := true) "{A} または {B} への所属を仮定します。"
  Hint (hidden := true) (strict := true) "入力例　`intro hx`"
  intro hx
  Hint (strict := true) "目標は `{E} {x} {S}` です。第7問の逆方向を使います。"
  Hint (hidden := true) (strict := true) "入力例　`exact TextII.binaryUnionBackward {E} {A} {B} {C} {S} {x} {hC} {hS} {hx}`"
  exact TextII.binaryUnionBackward E A B C S x hC hS hx

NewDefinition TextII.UnionAxiom
NewTheorem TextII.binaryUnionForward TextII.binaryUnionBackward

Conclusion "
### 証明を振り返る
対の公理で二集合を一つにまとめ、和集合の公理でその元を集めます。所属条件を両向きに確認すると、求める二集合の和になります。
"
