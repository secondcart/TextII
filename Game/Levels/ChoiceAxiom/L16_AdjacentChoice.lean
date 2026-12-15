import Game.Topics.ChoiceAxiom

open Set

World "ChoiceAxiom"
Level 16
Title "演習24.3(1)-A：隣接する自然数から小さい方を選ぶ"

Introduction "A_n は n と n+1 からなる集合です。明示的に n を選ぶので一般の選択原理は不要です。"

/-- 演習24.3(1)-A：隣接する自然数から小さい方を選ぶ。 -/
Statement : TextII.IsChoiceFunction TextII.adjacentFamily (fun n => n) := by
  Hint "任意の自然数 n を取ります。"
  intro n
  Hint "選択条件を具体的な集合への所属に変換します。"
  change n ∈ ({n, n + 1} : Set ℕ)
  Hint "n は最初に挿入した元です。"
  exact Set.mem_insert_iff.mpr (Or.inl rfl)

NewDefinition TextII.adjacentFamily
NewTheorem TextII.countableChoice

Conclusion "演習24.3(1)-A：隣接する自然数から小さい方を選ぶを証明できました。"
