import Game.Topics.EquivalenceRelations

World "EquivalenceRelations"
Level 3
Title "3を法とする合同：不成立"

Introduction "1-2 は3の倍数ではありません。合同と仮定して矛盾を導きます。"

/-- 3を法とする合同：不成立。表示された命題を証明してください。 -/
Statement : ¬ TextII.modRel 3 1 2 := by
  Hint "1 と 2 が合同と仮定します。"
  intro h
  Hint "1-2=3*k を満たす整数を取り出します。"
  rcases h with ⟨k, hk⟩
  Hint "このような整数 k は存在しません。"
  omega


Conclusion "合同でないことも存在命題の否定として証明できます。"
