import Game.Topics.ZFCAxioms

open Set

World "ZFCAxioms"
Level 8
Title "対と和集合の公理から二集合の和の存在"

Introduction "和集合公理は集合族に適用します。二集合の和を作るには、対の公理でまず集合族を作る必要があります。"

/-- 対と和集合の公理から二集合の和の存在。 -/
Statement {U : Type*} (E : U → U → Prop) (hPair : TextII.PairAxiom E) (hUnion : TextII.UnionAxiom E) (A B : U) : ∃ S : U, ∀ x : U, E x S ↔ E x A ∨ E x B := by
  Hint "まず A と B からなる集合族 C を作ります。"
  Hint (hidden := true) "入力例：`rcases hPair A B with ⟨C, hC⟩`。変数名は画面に合わせてください。"
  rcases hPair A B with ⟨C, hC⟩
  Hint "次に和集合公理を C に適用します。"
  Hint (hidden := true) "入力例：`rcases hUnion C with ⟨S, hS⟩`。変数名は画面に合わせてください。"
  rcases hUnion C with ⟨S, hS⟩
  Hint "S を和集合の証人とします。"
  Hint (hidden := true) "入力例：`refine ⟨S, ?_⟩`。変数名は画面に合わせてください。"
  refine ⟨S, ?_⟩
  Hint "任意の対象 x の所属条件を証明します。"
  Hint (hidden := true) "入力例：`intro x`。変数名は画面に合わせてください。"
  intro x
  Hint "同値の二方向を証明します。"
  Hint (hidden := true) "入力例：`constructor`。変数名は画面に合わせてください。"
  constructor
  Hint "S への所属を仮定します。"
  Hint (hidden := true) "入力例：`intro hx`。変数名は画面に合わせてください。"
  intro hx
  Hint "第6問の順方向を使います。"
  Hint (hidden := true) "入力例：`exact TextII.binaryUnionForward E A B C S x hC hS hx`。変数名は画面に合わせてください。"
  exact TextII.binaryUnionForward E A B C S x hC hS hx
  Hint "A または B への所属を仮定します。"
  Hint (hidden := true) "入力例：`intro hx`。変数名は画面に合わせてください。"
  intro hx
  Hint "第7問の逆方向を使います。"
  Hint (hidden := true) "入力例：`exact TextII.binaryUnionBackward E A B C S x hC hS hx`。変数名は画面に合わせてください。"
  exact TextII.binaryUnionBackward E A B C S x hC hS hx

NewDefinition TextII.UnionAxiom
NewTheorem TextII.binaryUnionForward TextII.binaryUnionBackward

Conclusion "対と和集合の公理から二集合の和の存在を証明できました。\n\n### 証明の流れとLeanの対応\n1. 仮定を分解し、必要な証人や条件を取り出す。 まず A と B からなる集合族 C を作ります。 Lean：`rcases hPair A B with ⟨C, hC⟩`\n2. 仮定を分解し、必要な証人や条件を取り出す。 次に和集合公理を C に適用します。 Lean：`rcases hUnion C with ⟨S, hS⟩`\n3. 現在のゴールに対応する証明操作を行う。 S を和集合の証人とします。 Lean：`refine ⟨S, ?_⟩`\n4. 仮定を置くか、任意の対象を固定する。 任意の対象 x の所属条件を証明します。 Lean：`intro x`\n5. 結論を構成する条件を個別に示す。 同値の二方向を証明します。 Lean：`constructor`\n6. 仮定を置くか、任意の対象を固定する。 S への所属を仮定します。 Lean：`intro hx`\n7. 得られた証明を現在の結論に適用する。 第6問の順方向を使います。 Lean：`exact TextII.binaryUnionForward E A B C S x hC hS hx`\n8. 仮定を置くか、任意の対象を固定する。 A または B への所属を仮定します。 Lean：`intro hx`\n9. 得られた証明を現在の結論に適用する。 第7問の逆方向を使います。 Lean：`exact TextII.binaryUnionBackward E A B C S x hC hS hx`"
