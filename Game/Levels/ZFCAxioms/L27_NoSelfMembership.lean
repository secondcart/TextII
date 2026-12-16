import Game.Topics.ZFCAxioms

open Set

World "ZFCAxioms"
Level 27
Title "対と正則性から自己所属の不存在"

Introduction "Russell の逆理には正則性は不要でした。今回は一般の自己所属の不存在を対と正則性の仮定から証明します。"

/-- 対と正則性から自己所属の不存在。 -/
Statement {U : Type*} (E : U → U → Prop) (hPair : TextII.PairAxiom E) (hFound : TextII.FoundationAxiom E) (x : U) : ¬ E x x := by
  Hint "x が自身に属すると仮定します。"
  Hint (hidden := true) "入力例：`intro hxx`。変数名は画面に合わせてください。"
  intro hxx
  Hint "唯一の元が x である対象 C を作ります。"
  Hint (hidden := true) "入力例：`rcases TextII.singletonExists E hPair x with ⟨C, hC⟩`。変数名は画面に合わせてください。"
  rcases TextII.singletonExists E hPair x with ⟨C, hC⟩
  Hint (strict := true) "x は C の元です。"
  Hint (hidden := true) "入力例：`have hxC : E x C := (hC x).mpr rfl`。変数名は画面に合わせてください。"
  have hxC : E x C := (hC x).mpr rfl
  Hint "C は非空なので正則性を適用します。"
  Hint (hidden := true) "入力例：`rcases hFound C ⟨x, hxC⟩ with ⟨z, hzC, hz⟩`。変数名は画面に合わせてください。"
  rcases hFound C ⟨x, hxC⟩ with ⟨z, hzC, hz⟩
  Hint (strict := true) "C の元 z は x に等しいと分かります。"
  Hint (hidden := true) "入力例：`have hzx : z = x := (hC z).mp hzC`。変数名は画面に合わせてください。"
  have hzx : z = x := (hC z).mp hzC
  Hint "z を x に置き換えます。"
  Hint (hidden := true) "入力例：`subst z`。変数名は画面に合わせてください。"
  subst z
  Hint "x が x と C の両方に属し矛盾します。"
  Hint (hidden := true) "入力例：`exact hz x hxx hxC`。変数名は画面に合わせてください。"
  exact hz x hxx hxC

NewTheorem TextII.singletonExists TextII.foundationWitness

Conclusion "対と正則性から自己所属の不存在を証明できました。\n\n### 証明の流れとLeanの対応\n1. 仮定を置くか、任意の対象を固定する。 x が自身に属すると仮定します。 Lean：`intro hxx`\n2. 仮定を分解し、必要な証人や条件を取り出す。 唯一の元が x である対象 C を作ります。 Lean：`rcases TextII.singletonExists E hPair x with ⟨C, hC⟩`\n3. 後で利用する中間結果を証明する。 x は C の元です。 Lean：`have hxC : E x C := (hC x).mpr rfl`\n4. 仮定を分解し、必要な証人や条件を取り出す。 C は非空なので正則性を適用します。 Lean：`rcases hFound C ⟨x, hxC⟩ with ⟨z, hzC, hz⟩`\n5. 後で利用する中間結果を証明する。 C の元 z は x に等しいと分かります。 Lean：`have hzx : z = x := (hC z).mp hzC`\n6. 等しい対象を置き換える。 z を x に置き換えます。 Lean：`subst z`\n7. 得られた証明を現在の結論に適用する。 x が x と C の両方に属し矛盾します。 Lean：`exact hz x hxx hxC`"
