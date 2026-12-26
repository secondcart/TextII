import Game.Topics.ZFCAxioms

open Set

World "ZFCAxioms"
Level 8
Title "対と和集合の公理から二集合の和を作る"

Introduction "
第6・7問の `C` と `S` を、どの公理から、どの順に手に入れればよいでしょうか。
"

/-- 対と和集合の公理から二集合の和を作る。 -/
Statement {U : Type*} (E : U → U → Prop) (hPair : TextII.PairAxiom E) (hUnion : TextII.UnionAxiom E) (A B : U) : ∃ S : U, ∀ x : U, E x S ↔ E x A ∨ E x B := by
  Hint (strict := true) "二つの対象を一つにまとめる公理で、和集合を取る前の集合族を作ります。"
  Hint (hidden := true) (strict := true) "入力例　`rcases {hPair} {A} {B} with ⟨C, hC⟩`"
  rcases hPair A B with ⟨C, hC⟩
  Hint (strict := true) "`{hUnion}` の引数には、得た集合族 `{C}` を与えます。"
  Hint (hidden := true) (strict := true) "入力例　`rcases {hUnion} {C} with ⟨S, hS⟩`"
  rcases hUnion C with ⟨S, hS⟩
  Hint "どの対象が二集合の和の候補ですか。"
  Hint (hidden := true) "入力例　`refine ⟨{S}, ?_⟩`"
  refine ⟨S, ?_⟩
  Hint "所属を調べる対象を固定します。"
  Hint (hidden := true) "入力例　`intro x`"
  intro x
  Hint "第6問と第7問に対応する二方向に分けましょう。"
  Hint (hidden := true) "入力例　`constructor`"
  constructor
  Hint "和集合の側への所属を受け取ります。"
  Hint (hidden := true) "入力例　`intro hx`"
  intro hx
  Hint "`{hC}` と `{hS}` をそろえて第6問の順方向を使います。"
  Hint (hidden := true) "入力例　`exact TextII.binaryUnionForward {E} {A} {B} {C} {S} {x} {hC} {hS} {hx}`"
  exact TextII.binaryUnionForward E A B C S x hC hS hx
  Hint "今度は二つの候補への所属の選言を受け取ります。"
  Hint (hidden := true) "入力例　`intro hx`"
  intro hx
  Hint "同じ対と和集合を指定して、第7問の逆方向を使いましょう。"
  Hint (hidden := true) "入力例　`exact TextII.binaryUnionBackward {E} {A} {B} {C} {S} {x} {hC} {hS} {hx}`"
  exact TextII.binaryUnionBackward E A B C S x hC hS hx

NewDefinition TextII.UnionAxiom

NewTheorem TextII.binaryUnionExists
DisabledTheorem TextII.binaryUnionExists

Conclusion "
### 証明を振り返る
まず対の公理で `{A, B}` を作り、次に和集合公理でその中身を集めます。得られた集合に属することと、`A` または `B` に属することの同値は、第6・7問で両方向とも証明済みです。
"
