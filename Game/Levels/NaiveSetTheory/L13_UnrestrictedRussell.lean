import Game.Topics.NaiveSetTheory

open Set

World "NaiveSetTheory"
Level 13
Title "無制限な内包からRussellの条件を得る"

Introduction "Unrestricted は条件を表す述語 P 全体を量化する教材用の高階論理による抽象化です。一階の公理図式そのものではありません。"

/-- 無制限な内包からRussellの条件を得る。 -/
Statement {U : Type*} (E : U → U → Prop) (h : TextII.Unrestricted E) : ∃ R : U, TextII.RussellSpec E R := by
  Hint "任意の条件として自己所属しないという条件を選びます。"
  Hint (hidden := true) "入力例：`exact h (fun x => ¬ E x x)`。変数名は画面に合わせてください。"
  exact h (fun x => ¬ E x x)

NewDefinition TextII.Unrestricted

Conclusion "無制限な内包からRussellの条件を得るを証明できました。\n\n### 証明の流れとLeanの対応\n1. 得られた証明を現在の結論に適用する。 任意の条件として自己所属しないという条件を選びます。 Lean：`exact h (fun x => ¬ E x x)`"
