import Game.Topics.NaturalConstruction

open Set

World "NaturalConstruction"
Level 23
Title "基底段階と帰納段階から帰納的集合を作る"

Introduction "基底段階と帰納段階から帰納的集合を作る。仮定と証明目標を確認しましょう。"

/-- 基底段階と帰納段階から帰納的集合を作る。 -/
Statement {U : Type*} (z : U) (s : U → U) (I : Set U) (P : U → Prop) (h0 : P z) (hStep : ∀ n ∈ TextII.omegaOf z s I, P n → P (s n)) : TextII.IsInductiveSet z s (TextII.omegaPredicate z s I P) := by
  Hint "帰納性の二条件を証明します。"
  constructor
  Hint "0 は ω に属し P も満たします。"
  exact ⟨TextII.omegaZero z s I, h0⟩
  Hint "性質 P を満たす ω の元を取ります。"
  intro n hn
  Hint "後者も ω に属し帰納段階から P を満たします。"
  exact ⟨TextII.omegaSucc z s I n hn.1, hStep n hn.1 hn.2⟩

NewTheorem TextII.omegaPredicateSubset

Conclusion "基底段階と帰納段階から帰納的集合を作るを証明できました。"
