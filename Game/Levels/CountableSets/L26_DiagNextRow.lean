import Game.Topics.CountableSets

open Set

World "CountableSets"
Level 26
Title "全射性の準備：次の対角線へ"

Introduction "全射性の準備：次の対角線へ。各段階で仮定とゴールの対応を確認しましょう。"

/-- 全射性の準備：次の対角線へ。 -/
Statement (a k : ℕ) (h : TextII.diagCode (a, 0) = k) : TextII.diagCode (0, a + 1) = k + 1 := by
  Hint "現在の番号の式を展開します。"
  change TextII.tri (a + 0) + a = k at h
  Hint "次の対角線の最初の組を展開します。"
  change TextII.tri (0 + (a + 1)) + 0 = k + 1
  Hint "0との加法だけを簡約します。"
  simp only [Nat.add_zero, Nat.zero_add] at h ⊢
  Hint "三角数の再帰定義を展開します。"
  change TextII.tri a + (a + 1) = k + 1
  Hint "現在の番号より1大きいことを確認します。"
  omega

NewTheorem TextII.diagInj

Conclusion "証明完了。ここで確認した内容を次の問題でも利用します。"
