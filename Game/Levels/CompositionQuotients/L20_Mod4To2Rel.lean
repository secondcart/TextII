import Game.Topics.CompositionQuotients

World "CompositionQuotients"
Level 20
Title "例16.5：法4の合同なら法2の合同"

Introduction "差が 4k なら 2(2k) と書けます。"

/-- 例16.5：法4の合同なら法2の合同。 -/
Statement (a b : ℤ) (h : TextII.modRel 4 a b) : TextII.modRel 2 a b := by
  Hint "法4の合同の証人を取り出します。"
  rcases h with ⟨k, hk⟩
  Hint "法2の合同を展開します。"
  unfold TextII.modRel
  Hint "証人 2 * k を選びます。"
  refine ⟨2 * k, ?_⟩
  Hint "差を hk で書き換えます。"
  rw [hk]
  Hint "積の等式を証明します。"
  ring


Conclusion "代表元によらないことの根拠です。"
