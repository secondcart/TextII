import Game.Topics.EquivalenceRelations

World "EquivalenceRelations"
Level 4
Title "任意の法についての反射性"

Introduction "3 に限らず任意の整数 d について証明します。前回の TextII.RelRefl を再利用します。"

/-- 任意の法についての反射性。表示された命題を証明してください。 -/
Statement (d : ℤ) : TextII.RelRefl (TextII.modRel d) := by
  Hint "任意の整数 m を取ります。"
  intro m
  Hint "合同関係の定義を展開します。"
  unfold TextII.modRel
  Hint "m-m=d*0 となる証人 0 を選びます。"
  refine ⟨0, ?_⟩
  Hint "整式の等式を証明します。"
  ring


Conclusion "証人は d の値によらず 0 です。"
