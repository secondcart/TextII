import Game.Topics.Relations

World "Relations"
Level 27
Title "補充演習：厳密な大小関係は反射的でない"

Introduction "反射性を否定するには、自分自身と関係にない元を一つ選べば十分です。"

/-- 補充演習：厳密な大小関係は反射的でない。表示された命題を証明してください。 -/
Statement : ¬ TextII.RelRefl TextII.lessRel := by
  Hint "反射性が成立すると仮定します。"
  intro h
  Hint "全称命題の形に展開します。"
  unfold TextII.RelRefl at h
  Hint "具体的な整数 0 に適用します。"
  have h0 : TextII.lessRel 0 0 := h 0
  Hint "関係の定義を展開します。"
  change (0 : ℤ) < 0 at h0
  Hint "0 < 0 は矛盾です。"
  norm_num at h0

NewTheorem TextII.evenDiffTrans

Conclusion "0 < 0 は偽です。すべての元について反例を示す必要はありません。"
