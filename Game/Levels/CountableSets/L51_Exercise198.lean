import Game.Topics.CountableSets

open Set

World "CountableSets"
Level 51
Title "演習19.8-C：可算無限性"

Introduction "演習19.8-C：可算無限性。各段階で仮定とゴールの対応を確認しましょう。"

/-- 演習19.8-C：可算無限性。 -/
Statement : TextII.CountablyInfinite (ℕ × Fin 3) := by
  Hint "単射性と全射性をまとめ、逆向きの全単射を選びます。"
  exact ⟨(Equiv.ofBijective TextII.block3 ⟨TextII.block3Inj, TextII.block3Surj⟩).symm⟩

NewTheorem TextII.block3Surj

Conclusion "証明完了。ここで確認した内容を次の問題でも利用します。"
