import Game.Topics.NaiveSetTheory

open Set

World "NaiveSetTheory"
Level 13
Title "無制限な内包からRussellの条件を得る"

Introduction "
Unrestricted は条件を表す述語 P 全体を量化する教材用の高階論理による抽象化です。一階の公理図式そのものではありません。
"

/-- 無制限な内包からRussellの条件を得る。 -/
Statement {U : Type*} (E : U → U → Prop) (h : TextII.Unrestricted E) : ∃ R : U, TextII.RussellSpec E R := by
  Hint (strict := true) "任意の条件として自己所属しないという条件を選びます。"
  Hint (hidden := true) (strict := true) "入力例　`exact {h} (fun x => ¬ {E} x x)`"
  exact h (fun x => ¬ E x x)

NewDefinition TextII.Unrestricted

Conclusion "
### 証明を振り返る
任意の条件で対象を集められると仮定すれば、「自分自身に属さない」という条件も選べます。その一例だけで Russell の条件が得られます。
"
