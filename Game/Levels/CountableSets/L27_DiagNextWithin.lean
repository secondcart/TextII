import Game.Topics.CountableSets

open Set

World "CountableSets"
Level 27
Title "全射性の準備：同じ対角線を進む"

Introduction "全射性の準備：同じ対角線を進む。各段階で仮定とゴールの対応を確認しましょう。"

/-- 全射性の準備：同じ対角線を進む。 -/
Statement (a b k : ℕ) (h : TextII.diagCode (a, b + 1) = k) : TextII.diagCode (a + 1, b) = k + 1 := by
  Hint "現在の番号の式を展開します。"
  change TextII.tri (a + (b + 1)) + a = k at h
  Hint "次の組の番号の式を展開します。"
  change TextII.tri (a + 1 + b) + (a + 1) = k + 1
  Hint "対角線の和は変わりません。"
  have hs : a + 1 + b = a + (b + 1) := by omega
  Hint "三角数の引数を共通にします。"
  rw [hs]
  Hint "第一成分が1増えたので番号も1増えます。"
  omega

NewTheorem TextII.diagNextRow

Conclusion "証明完了。ここで確認した内容を次の問題でも利用します。"
