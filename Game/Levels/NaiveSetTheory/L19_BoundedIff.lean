import Game.Topics.NaiveSetTheory

open Set

World "NaiveSetTheory"
Level 19
Title "追加仮定の下で自己所属と否定が同値になる"

Introduction "R が A に属するという追加仮定 hRA を用いて、自己所属とその否定の同値を証明します。逆方向で hRA が必要になることを確認しましょう。"

/-- 追加仮定の下で自己所属と否定が同値になる。 -/
Statement {U : Type*} (E : U → U → Prop) (A R : U) (hR : TextII.BoundedRussellSpec E A R) (hRA : E R A) : E R R ↔ ¬ E R R := by
  Hint "同値を二方向の含意に分けます。"
  constructor
  Hint "まず R が自身に属すると仮定します。"
  intro hRR
  Hint "所属条件から連言を取り出します。"
  have h : E R A ∧ ¬ E R R := (hR R).mp hRR
  Hint "第二成分が自己所属の否定です。"
  exact h.2
  Hint "逆方向では自己所属しないと仮定します。"
  intro hnRR
  Hint "ここで追加仮定 hRA が必要になります。"
  have h : E R A ∧ ¬ E R R := ⟨hRA, hnRR⟩
  Hint "限定された所属条件の逆方向で R の自己所属を得ます。"
  exact (hR R).mpr h


Conclusion "追加仮定の下で自己所属と否定が同値になるを証明できました。"
