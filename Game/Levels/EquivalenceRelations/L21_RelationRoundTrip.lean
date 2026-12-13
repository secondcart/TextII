import Game.Topics.EquivalenceRelations

World "EquivalenceRelations"
Level 21
Title "定理11.6：同値関係を一往復して復元する"

Introduction "同値関係から同値類全体を作り、同じ同値類に属する関係を作ります。元の関係と同値であることを証明します。"

/-- 定理11.6：同値関係を一往復して復元する。表示された命題を証明してください。 -/
Statement {α : Type*} {R : α → α → Prop} (h : Equivalence R) (a b : α) : TextII.sameBlock (TextII.classes R) a b ↔ R a b := by
  Hint "双方向を示します。"
  constructor
  Hint "a,b が同じ同値類に属すると仮定します。"
  intro hab
  Hint "共通のブロックを取り出します。"
  rcases hab with ⟨S, hS, ha, hb⟩
  Hint "S が c の同値類であることを取り出します。"
  rcases hS with ⟨c, heq⟩
  Hint "S を c の同値類に置き換えます。"
  subst S
  Hint "a の所属を関係に変えます。"
  change R a c at ha
  Hint "b の所属を関係に変えます。"
  change R b c at hb
  Hint "a から c、c から b をつなぎます。"
  exact h.trans ha (h.symm hb)
  Hint "逆向きでは R a b を仮定します。"
  intro hab
  Hint "b の同値類を共通のブロックとして選びます。"
  exact ⟨TextII.eqClass R b, ⟨b, rfl⟩, hab, h.refl b⟩


NewTheorem TextII.partitionEquiv

Conclusion "各 a,b について元の関係を復元できました。"
