import Game.Topics.AdvancedExercises

open Set

World "AdvancedExercises"
Level 32
Title "偶数添字から第一の列を復元する"

Introduction "Leanの添字は0から始まるので第一の列は偶数添字です。"

/-- 偶数添字から第一の列を復元する。 -/
Statement (p : TextII.BitSeq × TextII.BitSeq) (n : ℕ) : TextII.interleave p (2 * n) = p.1 n := by
  Hint "偶数の余りを計算します。"
  have hm : (2 * n) % 2 = 0 := by omega
  Hint "2で割った商を計算します。"
  have hd : (2 * n) / 2 = n := by omega
  Hint "交互配置の定義と二つの等式を使います。"
  simp [TextII.interleave, hm, hd]

NewDefinition TextII.interleave
NewTheorem TextII.psiInj

Conclusion "この問題をクリアしました。証明の各段階で使った定義と定理を振り返りましょう。"
