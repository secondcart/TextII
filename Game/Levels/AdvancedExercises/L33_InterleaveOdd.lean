import Game.Topics.AdvancedExercises

open Set

World "AdvancedExercises"
Level 33
Title "奇数添字から第二の列を復元する"

Introduction "第二の列は奇数添字から復元します。"

/-- 奇数添字から第二の列を復元する。 -/
Statement (p : TextII.BitSeq × TextII.BitSeq) (n : ℕ) : TextII.interleave p (2 * n + 1) = p.2 n := by
  Hint "奇数の余りを計算します。"
  have hm : (2 * n + 1) % 2 = 1 := by omega
  Hint "自然数の除法では余りを切り捨てます。"
  have hd : (2 * n + 1) / 2 = n := by omega
  Hint "交互配置の定義を整理します。"
  simp [TextII.interleave, hm, hd]

NewTheorem TextII.interleaveEven

Conclusion "この問題をクリアしました。証明の各段階で使った定義と定理を振り返りましょう。"
