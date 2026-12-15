import Game.Topics.NumberConstruction

open Set

World "NumberConstruction"
Level 44
Title "演習26.3(4)：異なる定数列は同値でない"

Introduction "演習26.3(4)：異なる定数列は同値でない。定義と既習の定理を一つずつ使いましょう。"

/-- 演習26.3(4)：異なる定数列は同値でない。 -/
Statement (q r : ℚ) (hne : q ≠ r) : ¬ TextII.seqRel (TextII.constSeq q) (TextII.constSeq r) := by
  Hint "同値と仮定します。"
  intro h
  Hint "差が0でないことを示します。"
  have hd : q - r ≠ 0 := sub_ne_zero.mpr hne
  Hint "絶対値は正です。"
  have hp : 0 < |q - r| := abs_pos.mpr hd
  Hint "その絶対値を誤差として指定します。"
  rcases h |q - r| hp with ⟨N, hN⟩
  Hint "添字 N で評価します。"
  have he := hN N (le_refl N)
  Hint "定数列の差を展開します。"
  change |q - r| < |q - r| at he
  Hint "厳密な大小関係の反射性の否定に矛盾します。"
  exact (lt_irrefl _) he

NewTheorem TextII.nearOneSame

Conclusion "この問題をクリアしました。次の問題へ進みましょう。"
