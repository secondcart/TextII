import Game.Topics.ZFCAxioms

open Set

World "ZFCAxioms"
Level 30
Title "正則性：すべての元に内部の先行元があることは不可能"

Introduction "有限の循環を一つの集合にまとめられれば、どの元にもその集合内の先行元が存在します。この一般的な矛盾の形を証明します。"

/-- 正則性：すべての元に内部の先行元があることは不可能。 -/
Statement {U : Type*} (E : U → U → Prop) (hFound : TextII.FoundationAxiom E) (A : U) (hA : ∃ x : U, E x A) (hPred : ∀ x : U, E x A → ∃ y : U, E y A ∧ E y x) : False := by
  Hint "正則性から A と共通の元を持たない x を取ります。"
  Hint (hidden := true) "入力例：`rcases hFound A hA with ⟨x, hxA, hx⟩`。変数名は画面に合わせてください。"
  rcases hFound A hA with ⟨x, hxA, hx⟩
  Hint "追加仮定では x にも A 内の先行元 y が存在します。"
  Hint (hidden := true) "入力例：`rcases hPred x hxA with ⟨y, hyA, hyx⟩`。変数名は画面に合わせてください。"
  rcases hPred x hxA with ⟨y, hyA, hyx⟩
  Hint "y が x と A の両方に属して矛盾します。"
  Hint (hidden := true) "入力例：`exact hx y hyx hyA`。変数名は画面に合わせてください。"
  exact hx y hyx hyA

NewTheorem TextII.noTwoCycleExists

Conclusion "正則性：すべての元に内部の先行元があることは不可能を証明できました。\n\n### 証明の流れとLeanの対応\n1. 仮定を分解し、必要な証人や条件を取り出す。 正則性から A と共通の元を持たない x を取ります。 Lean：`rcases hFound A hA with ⟨x, hxA, hx⟩`\n2. 仮定を分解し、必要な証人や条件を取り出す。 追加仮定では x にも A 内の先行元 y が存在します。 Lean：`rcases hPred x hxA with ⟨y, hyA, hyx⟩`\n3. 得られた証明を現在の結論に適用する。 y が x と A の両方に属して矛盾します。 Lean：`exact hx y hyx hyA`"
