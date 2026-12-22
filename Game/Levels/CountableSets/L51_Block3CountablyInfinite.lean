import Game.Topics.CountableSets

open Set

World "CountableSets"
Level 51
Title "ℕ × Fin 3 は可算無限"

Introduction "
第49・50問から、1 行に 3 個ずつ並ぶ表をどんな順に読めますか。目標の全単射が表から番号へ向かうのか、番号から表へ向かうのかに注意しましょう。
"

/-- ℕ × Fin 3 は可算無限。 -/
Statement : TextII.CountablyInfinite (ℕ × Fin 3) := by
  Hint "単射性と全射性をまとめ、逆向きの全単射を選びます。"
  Hint (hidden := true) "入力例　`exact ⟨(Equiv.ofBijective TextII.block3 ⟨TextII.block3Inj, TextII.block3Surj⟩).symm⟩`"
  exact ⟨(Equiv.ofBijective TextII.block3 ⟨TextII.block3Inj, TextII.block3Surj⟩).symm⟩

NewTheorem TextII.block3Surj

Conclusion "
### 紙の証明
`TextII.block3` は各欄に重複も欠番もなく番号を付けます。`Equiv.ofBijective` で全単射にまとめ、その逆向きを取ると、ℕ から ℕ × Fin 3 への対応が得られます。商と余りを使えばこの逆写像を直接書くこともできます。
"
