import Game.Topics.NaiveSetTheory

open Set

World "NaiveSetTheory"
Level 11
Title "Russellの逆理：仮定から矛盾"

Introduction "Russellの逆理：仮定から矛盾。仮定と目標の意味を一つずつ確かめましょう。"

/-- Russellの逆理：仮定から矛盾。 -/
Statement {U : Type*} (E : U → U → Prop) (R : U) (hR : TextII.RussellSpec E R) : False := by
  Hint (strict := true) "前問で得た自己所属とその否定の同値を取り出します。"
  Hint (hidden := true) "入力例：`have h : E R R ↔ ¬ E R R := TextII.russellSelf E R hR`。変数名は画面に合わせてください。"
  have h : E R R ↔ ¬ E R R := TextII.russellSelf E R hR
  Hint "第21ワールドの論理的補題を適用します。"
  Hint (hidden := true) "入力例：`exact TextII.cantorNotIffNot (E R R) h`。変数名は画面に合わせてください。"
  exact TextII.cantorNotIffNot (E R R) h

NewTheorem TextII.russellSelf

Conclusion "矛盾は RussellSpec を満たす R を仮定したことから生じます。正則性公理は仮定していません。\n\n### 証明の流れとLeanの対応\n1. 後で利用する中間結果を証明する。 前問で得た自己所属とその否定の同値を取り出します。 Lean：`have h : E R R ↔ ¬ E R R := TextII.russellSelf E R hR`\n2. 得られた証明を現在の結論に適用する。 第21ワールドの論理的補題を適用します。 Lean：`exact TextII.cantorNotIffNot (E R R) h`"
