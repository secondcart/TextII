import Game.Topics.CountableSets

open Set

World "CountableSets"
Level 32
Title "最初の番号の最小性"

Introduction "最初の番号の最小性。各段階で仮定とゴールの対応を確認しましょう。"

/-- 最初の番号の最小性。 -/
Statement {α : Type*} (e : ℕ → α) (he : Function.Surjective e) (a : α) (n : ℕ) (hn : e n = a) : TextII.firstIndex e he a ≤ n := by
  Hint "等号条件の決定可能性を用意します。"
  classical
  Hint "定義を展開します。"
  unfold TextII.firstIndex
  Hint "条件を満たす任意の番号は最初の番号以上です。"
  exact Nat.find_min' (he a) hn

NewTheorem Nat.find_min' TextII.firstIndexSpec

Conclusion "証明完了。ここで確認した内容を次の問題でも利用します。"
